import FJ.Combinatorics.PartialHadamards.RecoveryBasic
import FJ.Combinatorics.PartialHadamards.PathsChoices

/-!
# Counting local choices and complete greedy traces

The counts use lists without repetitions. The product rule counts
independent choices, and the disjoint-union rule counts histories with
different first moves, even when those histories later meet.
-/

namespace FJ.Combinatorics.PartialHadamards

open FJ.Lattices.LongShadows

namespace HasCard

variable {α β : Type} {P Q : α → Prop} {m n : Nat}

theorem unique (hp : HasCard P n) (hq : HasCard P m) : n = m := by
  obtain ⟨l, hl, rfl, he⟩ := hp
  obtain ⟨r, hr, rfl, he'⟩ := hq
  exact Nat.le_antisymm (hl.length_le_of_subset (fun x hx => (he' x).mpr ((he x).mp hx)))
    (hr.length_le_of_subset (fun x hx => (he x).mpr ((he' x).mp hx)))

theorem congr (hp : HasCard P n) (h : ∀ x, P x ↔ Q x) : HasCard Q n := by
  obtain ⟨l, hl, he, hc⟩ := hp
  exact ⟨l, hl, he, fun x => (hc x).trans (h x)⟩

theorem singleton (x : α) : HasCard (fun y => y = x) 1 :=
  ⟨[x], by simp, rfl, fun _ => List.mem_singleton⟩

theorem exists_mem (hp : HasCard P n) (hn : 0 < n) : ∃ x, P x := by
  obtain ⟨l, _, rfl, he⟩ := hp
  obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos hn
  exact ⟨x, (he _).mp hx⟩

theorem union (hp : HasCard P n) (hq : HasCard Q m)
    (hd : ∀ x, P x → Q x → False) : HasCard (fun x => P x ∨ Q x) (n+m) := by
  obtain ⟨l, hl, rfl, he⟩ := hp
  obtain ⟨r, hr, rfl, he'⟩ := hq
  refine ⟨l ++ r, List.nodup_append.mpr ⟨hl, hr, ?_⟩, List.length_append, ?_⟩
  · rintro a ha _ hb rfl
    exact hd _ ((he _).mp ha) ((he' _).mp hb)
  · intro x; rw [List.mem_append, he, he']

theorem image (hp : HasCard P n) (f : α → β)
    (hi : ∀ x y, P x → P y → f x = f y → x = y) :
    HasCard (fun z => ∃ x, P x ∧ f x = z) n := by
  obtain ⟨l, hl, rfl, he⟩ := hp
  refine ⟨l.map f, List.pairwise_map.mpr ?_, List.length_map f, ?_⟩
  · exact hl.imp_of_mem fun {x y} hx hy hne h =>
      hne (hi x y ((he x).mp hx) ((he y).mp hy) h)
  · intro y; simp only [List.mem_map, he]

/-- A union of equally sized, pairwise disjoint fibers. -/
theorem fibers (hp : HasCard P n) {R : α → β → Prop}
    (hr : ∀ x, P x → HasCard (R x) m)
    (hd : ∀ x y z, P x → P y → R x z → R y z → x = y) :
    HasCard (fun z => ∃ x, P x ∧ R x z) (n*m) := by
  obtain ⟨l, hl, rfl, he⟩ := hp
  have aux : ∀ s : List α, s.Nodup → s ⊆ l →
      HasCard (fun z => ∃ x ∈ s, R x z) (s.length*m) := by
    intro s hs hi
    induction s with
    | nil => exact ⟨[], by simp, by simp, by simp⟩
    | cons x s ih =>
      obtain ⟨hn, hs⟩ := List.nodup_cons.mp hs
      have hx := (he x).mp (hi List.mem_cons_self)
      have hi' : s ⊆ l := fun _ h => hi (List.mem_cons_of_mem _ h)
      have hd' : ∀ z, R x z → (∃ y ∈ s, R y z) → False := by
        rintro z hz ⟨y, hy, hz'⟩
        exact hn ((hd x y z hx ((he y).mp (hi' hy)) hz hz').symm ▸ hy)
      rw [List.length_cons, Nat.succ_mul, Nat.add_comm]
      apply ((hr x hx).union (ih hs hi') hd').congr
      intro z
      constructor
      · rintro (hz | ⟨y, hy, hz⟩)
        · exact ⟨x, List.mem_cons_self, hz⟩
        · exact ⟨y, List.mem_cons_of_mem _ hy, hz⟩
      · rintro ⟨y, hy, hz⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · exact Or.inl hz
        · exact Or.inr ⟨_, hy, hz⟩
  exact (aux l hl (.refl _)).congr (fun _ => by simp only [he])

theorem product (hp : HasCard P n) {R : β → Prop} (hr : HasCard R m) :
    HasCard (fun z : α × β => P z.1 ∧ R z.2) (n*m) := by
  have hh : ∀ x : α, P x → HasCard (fun z : α × β => z.1 = x ∧ R z.2) m := by
    intro x _
    apply (hr.image (fun y => (x,y)) (fun _ _ _ _ h => (Prod.mk.inj h).2)).congr
    rintro ⟨a,b⟩
    constructor
    · rintro ⟨y, hy, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨rfl, hy⟩
    · rintro ⟨rfl, hb⟩
      exact ⟨b, hb, rfl⟩
  apply (hp.fibers hh (fun _ _ _ _ _ hx hy => hx.1.symm.trans hy.1)).congr
  intro z
  exact ⟨fun ⟨_, hx, e, hz⟩ => ⟨e.symm ▸ hx, hz⟩, fun h => ⟨_, h.1, rfl, h.2⟩⟩

/-- Independent choices at finitely many positions. -/
theorem pi {P : Fin n → α → Prop} (k : Fin n → Nat)
    (h : ∀ i, HasCard (P i) (k i)) :
    HasCard (fun x : Fin n → α => ∀ i, P i (x i)) ((List.finRange n).map k).prod := by
  induction n with
  | zero =>
    have he : ∀ x : Fin 0 → α, x = Fin.elim0 := fun x => funext fun i => i.elim0
    exact (singleton (α := Fin 0 → α) Fin.elim0).congr
      (fun x => ⟨fun _ i => i.elim0, fun _ => he x⟩)
  | succ n ih =>
    let f : α × (Fin n → α) → (Fin (n+1) → α) :=
      fun z => Fin.cases (motive := fun _ => α) z.1 z.2
    have hi : Function.Injective f := by
      intro x y he
      apply Prod.ext
      · simpa only [f, Fin.cases_zero] using congrFun he 0
      · funext i; simpa only [f, Fin.cases_succ] using congrFun he i.succ
    have ht := ih (P := fun i => P i.succ) (fun i => k i.succ) (fun i => h i.succ)
    rw [List.finRange_succ, List.map_cons, List.prod_cons, List.map_map]
    apply (((h 0).product ht).image f (fun _ _ _ _ he => hi he)).congr
    intro x
    constructor
    · rintro ⟨⟨a,b⟩, ⟨ha,hb⟩, rfl⟩ i
      refine Fin.cases (motive := fun i => P i (f (a,b) i)) ?_ ?_ i
      · simpa only [f, Fin.cases_zero] using ha
      · intro j; simpa only [f, Fin.cases_succ] using hb j
    · intro hx
      refine ⟨(x 0, fun i => x i.succ), ⟨hx _, fun _ => hx _⟩, ?_⟩
      funext i
      refine Fin.cases (motive := fun i => f (x 0, fun j => x j.succ) i = x i) ?_ ?_ i
      · simp only [f, Fin.cases_zero]
      · intro j; simp only [f, Fin.cases_succ]

end HasCard
namespace ModCode

variable {m n k a b : Nat} {C E F G : ModCode m n}

theorem terminal_of_full (hn : n = 4*m) (hm : 3 ≤ m) (ho : m%2 = 1)
    (ht : E.t = n) : Terminal E := by
  intro F h
  have := h.target.t_le hn hm ho
  have := h.gain
  omega

/-- A nonempty set of possible moves has a largest gain. -/
theorem PositiveMove.exists_greedy (h : PositiveMove E F) (hn : n = 4*m)
    (hm : 3 ≤ m) (ho : m%2 = 1) : ∃ G, GreedyMove E G ∧ F.t ≤ G.t := by
  obtain ⟨d, ⟨G, hg, rfl⟩, hd⟩ := exists_min_nat
    (fun d => ∃ H, PositiveMove E H ∧ n-H.t = d) ⟨_, F, h, rfl⟩
  have hbest : ∀ H, PositiveMove E H → H.t ≤ G.t := by
    intro H hH
    have := hH.target.t_le hn hm ho
    have hb : ¬n-H.t < n-G.t := fun he => hd _ he ⟨H, hH, rfl⟩
    omega
  exact ⟨G, ⟨hg, hbest⟩, hbest F h⟩

theorem GreedyMove.tie (h : GreedyMove E F) (h' : GreedyMove E G) : F.t = G.t :=
  Nat.le_antisymm (h'.best F h.toPositiveMove) (h.best G h'.toPositiveMove)

theorem Terminal.maximal (ht : Terminal E) (hE : E.IsCode) (hp : Prime m)
    (hn : n = 4*m) (hm : 3 ≤ m) (ho : m%2 = 1)
    (x : IntVec n) (hx : IsSign x) (horth : ∀ y, IsRow E y → dotI x y = 0) : False := by
  have hb : sumFinInt x = 0 := (dotI_ones_right x).symm.trans
    (horth _ (mem_rows.mp hE.ones_mem_rows).1)
  have he : x ∉ E := by
    intro h
    have hh := horth _ ⟨h, hx, Or.inl hb⟩
    rw [hx.dot_self] at hh
    omega
  have hprime : Prime (E.order x) := by rw [order_prime_modulus hp he]; exact hp
  exact ht _ (positiveMove_adjoin hn hm ho hE hx hb hprime
    (fun y hy => (dotI_comm _ _).trans (horth _ (mem_rows.mp hy).1)))

theorem GreedyTerminal.row_injective (h : GreedyTerminal C E) (h' : GreedyTerminal C F)
    (hm : 0 < m) (hC : C.IsCode) (he : rows E = rows F) : E = F := by
  obtain ⟨_, hp⟩ := h.1
  obtain ⟨_, hp'⟩ := h'.1
  exact hp.greedy_positive.eq_of_rows_span hp'.greedy_positive hm hC (by rw [he])

theorem greedy_row_count (hm : 0 < m) (hC : C.IsCode) (h : HasCard (GreedyTerminal C) k) :
    HasCard (fun l => ∃ E, GreedyTerminal C E ∧ rows E = l) k :=
  h.image rows (fun _ _ hp hp' => hp.row_injective hp' hm hC)

/-- A terminal state contributes the empty continuation. -/
theorem Terminal.traces (ht : Terminal E) : HasCard (GreedyTrace E) 1 := by
  apply (HasCard.singleton []).congr
  intro l
  constructor
  · rintro rfl; exact .stop ht
  · intro h
    cases h with
    | stop => rfl
    | step h _ => exact False.elim (ht _ h.toPositiveMove)

/-- Different first moves are disjoint as histories, including when two
branches have exactly the same endpoint. -/
theorem traces_step (h : HasCard (GreedyMove E) a) (ha : 0 < a)
    (ht : ∀ F, GreedyMove E F → HasCard (GreedyTrace F) b) :
    HasCard (GreedyTrace E) (a*b) := by
  let R (F : ModCode m n) (l : List (ModCode m n)) :=
    ∃ r, GreedyTrace F r ∧ F :: r = l
  have hR : ∀ F, GreedyMove E F → HasCard (R F) b :=
    fun F hf => (ht _ hf).image (List.cons F) (fun _ _ _ _ he => (List.cons.inj he).2)
  have hd : ∀ F G l, GreedyMove E F → GreedyMove E G → R F l → R G l → F = G := by
    rintro F G l _ _ ⟨r, _, hr⟩ ⟨s, _, hs⟩
    exact (List.cons.inj (hr.trans hs.symm)).1
  apply (h.fibers hR hd).congr
  intro l
  constructor
  · rintro ⟨F, hf, r, hr, rfl⟩
    exact .step hf hr
  · intro hh
    cases hh with
    | stop he =>
      obtain ⟨F, hf⟩ := h.exists_mem ha
      exact False.elim (he F hf.toPositiveMove)
    | step hf hr => exact ⟨_, hf, _, hr, rfl⟩

theorem GreedyTrace.path {l : List (ModCode m n)} (h : GreedyTrace C l) :
    ∃ F, Path GreedyMove C F l.length ∧ Terminal F := by
  induction h with
  | stop ht => exact ⟨_, .nil _, ht⟩
  | step h _ ih =>
    obtain ⟨F, hp, ht⟩ := ih
    exact ⟨F, .cons h hp, ht⟩

theorem Path.greedy_terminal_eq (hp : Path GreedyMove E F k) (ht : Terminal E) :
    E = F ∧ k = 0 := by
  cases hp with
  | nil => exact ⟨rfl, rfl⟩
  | cons h _ => exact False.elim (ht _ h.toPositiveMove)

theorem TwoRounds.traces {u v w : Nat} (h : TwoRounds C a b u v w)
    (hu : 0 < u) (hv : 0 < v) (hn : n = 4*m) (hm : 3 ≤ m) (ho : m%2 = 1) :
    HasCard (GreedyTrace C) (u*v) := by
  apply traces_step h.first hu
  intro E he
  rw [← Nat.mul_one v]
  apply traces_step (h.next _ he) hv
  intro F hf
  exact (terminal_of_full hn hm ho (h.last_gain _ _ he hf).2).traces

end ModCode
end FJ.Combinatorics.PartialHadamards
