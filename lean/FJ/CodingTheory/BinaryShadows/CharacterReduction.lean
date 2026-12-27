import FJ.CodingTheory.BinaryShadows.GramForm
import FJ.CodingTheory.BinaryShadows.Projection

/-!
## The restriction step

Maximizing the dimension of a difference span forces occupancy and
pairing outside it. A rank drop of `d` then costs at least `2^d - 1`
support points. When a supporting line is tight and `d ≥ 2`, the pairs
give an entire direct summand.
-/
namespace FJ.BinaryShadows

open Classical
noncomputable section

/-- Difference operator `D_v f(u) = f(u) - σ_v f(u + v)` with sign fixed from `a(v)`. -/
def diffOp {r : Nat} (a : Word r → Int) (v : Word r) (f : Word r → Int) (u : Word r) : Int :=
  f u - isign (a v) * f (u ⊞ v)

theorem diffOp_comm {r : Nat} (a : Word r → Int) (v w : Word r) (f : Word r → Int) (u : Word r) :
    diffOp a v (diffOp a w f) u = diffOp a w (diffOp a v f) u := by
  unfold diffOp
  have heq : (u ⊞ v) ⊞ w = (u ⊞ w) ⊞ v := by
    rw [plus_assoc, plus_comm v w, ← plus_assoc]
  rw [heq, Int.mul_sub, Int.mul_sub, ← Int.mul_assoc, ← Int.mul_assoc,
    Int.mul_comm (isign (a v)) (isign (a w))]
  omega

theorem diffOp_shift {r : Nat} (a : Word r → Int) (v : Word r) (f : Word r → Int) (u : Word r) :
    diffOp a v f (u ⊞ v) = -isign (a v) * diffOp a v f u := by
  unfold diffOp
  rw [plus_assoc, plus_self, plus_zero]
  have hsq := isign_sq (a v)
  rw [Int.neg_mul, Int.mul_sub, ← Int.mul_assoc, hsq, Int.one_mul, Int.neg_sub]


/-- Each orbit of translation by a nonzero vector has one representative
with zero in a prescribed pivot position. -/
theorem card_split_shift {r : Nat} {v : Word r} {i : Fin r} (hi : v i = true)
    (P : Code r) (hp : ∀ x, P x → P (x ⊞ v)) :
    card P = 2 * card (fun x => P x ∧ x i = false) := by
  have h : card P = card (fun x => P x ∧ x i = true) +
      card (fun x => P x ∧ x i = false) := by
    apply card_split
    · intro x; cases x i <;> simp
    · intro x ha hb; have := ha.2; have := hb.2; grind
  have he : card (fun x => P x ∧ x i = true) = card (fun x => P x ∧ x i = false) := by
    apply card_biject (fun x => x ⊞ v) (fun x => x ⊞ v)
    · exact fun x hx => ⟨hp x hx.1, by simp [hx.2, hi]⟩
    · exact fun x hx => ⟨hp x hx.1, by simp [hx.2, hi]⟩
    · exact fun x _ => by simp [plus_assoc]
    · exact fun x _ => by simp [plus_assoc]
  rw [h, he, Nat.two_mul]

theorem diffSpan_self {r : Nat} {a : Word r → Int} (ha0 : a (zero r) = 0)
    {w : Word r} (hw : a w ≠ 0) : span (fun u => diffOp a w a u ≠ 0) w := by
  apply span.mem
  unfold diffOp
  rw [plus_self, ha0, Int.mul_zero, Int.sub_zero]
  exact hw

theorem diffSpan_sub {r : Nat} {V : Code r} (hV : Linear V) {a : Word r → Int}
    (hAV : ∀ u, a u ≠ 0 → V u) {w : Word r} (hw : a w ≠ 0) :
    ∀ z, span (fun u => diffOp a w a u ≠ 0) z → V z := by
  apply span_le hV
  intro u hu
  apply Classical.byContradiction
  intro huV
  have hau : a u = 0 := Classical.byContradiction fun h => huV (hAV u h)
  have huwV : ¬V (u ⊞ w) := fun h => huV (by
    have := hV.add_mem h (hAV w hw); simpa [plus_assoc] using this)
  have hauw : a (u ⊞ w) = 0 := Classical.byContradiction fun h => huwV (hAV _ h)
  unfold diffOp at hu
  rw [hau, hauw] at hu
  simp at hu

theorem diffSpan_pair {r : Nat} {a : Word r → Int} {v x : Word r} (hx : a x ≠ 0)
    (hn : ¬span (fun u => diffOp a v a u ≠ 0) x) : a (x ⊞ v) ≠ 0 := by
  have h : diffOp a v a x = 0 := Classical.byContradiction fun ht => hn (.mem ht)
  unfold diffOp at h
  intro he
  rw [he, Int.mul_zero, Int.sub_zero] at h
  exact hx h

private theorem exists_max_in_list {α : Type} (l : List α) (hne : l ≠ []) (f : α → Nat) :
    ∃ x ∈ l, ∀ y ∈ l, f y ≤ f x := by
  induction l with
  | nil => exact (hne rfl).elim
  | cons a l ih =>
    cases l with
    | nil => exact ⟨a, by simp, fun y hy => by simp at hy; subst hy; exact Nat.le_refl _⟩
    | cons b l =>
      obtain ⟨m, hm, hmax⟩ := ih (by simp)
      by_cases h : f a ≤ f m
      · refine ⟨m, List.mem_cons_of_mem a hm, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · exact h
        · exact hmax y hy
      · refine ⟨a, List.mem_cons_self, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · exact Nat.le_refl _
        · exact Nat.le_trans (hmax y hy) (by omega)

/-- Sum of `card {x | A x ∧ H (t ⊞ x)}` over `t ∈ T \ {0}` equals `card (A \ H)` when `V = H ⊕ T`. -/
private theorem coset_count {r : Nat} {V H T : Code r} {A : Word r → Prop}
    (hH : Linear H) (hT : Linear T)
    (hAV : ∀ x, A x → V x)
    (hdisj : ∀ x, H x → T x → x = zero r)
    (hsum : ∀ x, addSub H T x ↔ V x)
    {m : Nat} (hsize : ∀ t, T t → t ≠ zero r → card (fun x => A x ∧ H (t ⊞ x)) = m) :
    card (fun x => A x ∧ ¬H x) = m * (card T - 1) := by
  -- Partition `A \ H` by the unique `t ∈ T \ {0}` with `H (t ⊞ x)`.
  let ts := wlist (fun t => T t ∧ t ≠ zero r)
  have hts_len : ts.length = card T - 1 := by
    have hsplit : card T = card (fun t => T t ∧ t = zero r) + card (fun t => T t ∧ t ≠ zero r) := by
      apply card_split
      · intro t; by_cases h : t = zero r <;> simp [h]
      · intro t ha hb; exact hb.2 ha.2
    have h0 : card (fun t => T t ∧ t = zero r) = 1 := by
      rw [card_eq (Q := fun t => t = zero r) (fun t => ⟨And.right, by rintro rfl; exact ⟨hT.zero_mem, rfl⟩⟩),
        card_single]
    change card (fun t => T t ∧ t ≠ zero r) = card T - 1
    omega
  -- Sum over any nodup list `l` of elements of `T \ {0}`
  have sum_cosets : ∀ (l : List (Word r)), l.Nodup → (∀ t ∈ l, T t ∧ t ≠ zero r) →
      card (fun x => A x ∧ ∃ t ∈ l, H (t ⊞ x)) =
        (l.map fun t => card (fun x => A x ∧ H (t ⊞ x))).sum := by
    intro l
    induction l with
    | nil =>
      intro _ _
      simp [card_empty]
    | cons a l ih =>
      intro hnd hmem
      obtain ⟨hanl, hlnd⟩ := List.nodup_cons.mp hnd
      have ha := hmem a List.mem_cons_self
      have hl : ∀ t ∈ l, T t ∧ t ≠ zero r := fun t ht => hmem t (List.mem_cons_of_mem a ht)
      rw [List.map_cons, List.sum_cons, ← ih hlnd hl]
      apply card_split
      · intro x
        constructor
        · rintro ⟨hxA, t, ht, htx⟩
          rcases List.mem_cons.mp ht with rfl | htl
          · exact Or.inl ⟨hxA, htx⟩
          · exact Or.inr ⟨hxA, t, htl, htx⟩
        · rintro (⟨hxA, hax⟩ | ⟨hxA, t, htl, htx⟩)
          · exact ⟨hxA, a, List.mem_cons_self, hax⟩
          · exact ⟨hxA, t, List.mem_cons_of_mem a htl, htx⟩
      · rintro x ⟨_, hax⟩ ⟨_, t, htl, htx⟩
        have hdiff : H (a ⊞ t) := by
          have := hH.add_mem hax htx
          rwa [show (a ⊞ x) ⊞ (t ⊞ x) = a ⊞ t by
            funext i; simp only [plus_apply]; cases a i <;> cases t i <;> cases x i <;> rfl] at this
        have hTdiff : T (a ⊞ t) := hT.add_mem ha.1 (hl t htl).1
        have h0 := hdisj _ hdiff hTdiff
        have hat : a = t := by
          have := congrArg (· ⊞ t) h0
          simpa [plus_assoc] using this
        subst hat
        exact hanl htl
  have hall : ∀ x, (A x ∧ ¬H x) ↔ (A x ∧ ∃ t ∈ ts, H (t ⊞ x)) := by
    intro x
    constructor
    · rintro ⟨hxA, hxnH⟩
      obtain ⟨h, t, hh, ht, rfl⟩ := (hsum x).mpr (hAV x hxA)
      have ht0 : t ≠ zero r := by
        intro hz; rw [hz, plus_zero] at hxnH; exact hxnH hh
      refine ⟨hxA, t, mem_wlist.mpr ⟨ht, ht0⟩, ?_⟩
      rw [show t ⊞ (h ⊞ t) = h by
        funext i; simp only [plus_apply]; cases h i <;> cases t i <;> rfl]
      exact hh
    · rintro ⟨hxA, t, hts, htx⟩
      obtain ⟨ht, ht0⟩ := mem_wlist.mp hts
      refine ⟨hxA, fun hxH => ht0 ?_⟩
      have htH : H t := by
        have := hH.add_mem htx hxH
        simpa [plus_assoc] using this
      exact hdisj t htH ht
  have hcard_eq : card (fun x => A x ∧ ¬H x) =
      (ts.map fun t => card (fun x => A x ∧ H (t ⊞ x))).sum := by
    rw [card_eq hall]
    exact sum_cosets ts (nodup_wlist _) (fun _ ht => mem_wlist.mp ht)

  have hsum' (l : List (Word r)) (hl : ∀ t ∈ l, T t ∧ t ≠ zero r) :
      (l.map fun t => card (fun x => A x ∧ H (t ⊞ x))).sum = m * l.length := by
    induction l with
    | nil => simp
    | cons t l ih =>
      have ht := hl t List.mem_cons_self
      rw [List.map_cons, List.sum_cons, hsize t ht.1 ht.2,
        ih (fun s hs => hl s (List.mem_cons_of_mem t hs)), List.length_cons, Nat.mul_succ,
        Nat.add_comm]
  rw [hcard_eq, hsum' ts (fun _ ht => mem_wlist.mp ht), hts_len]

/-- Translation using a point in the sum of two different nonzero
quotient classes sends one fibre injectively into the other. The
common size is positive and even because of pairing by the pivot. -/
private theorem regular_fibres {r : Nat} {V H T A : Code r} {v : Word r}
    (hH : Linear H) (hT : Linear T) (hTV : ∀ x, T x → V x)
    (hdisj : ∀ x, H x → T x → x = zero r) (hvH : H v) (hv0 : v ≠ zero r)
    (hp : ∀ x, A x → ¬H x → A (x ⊞ v))
    (hocc : ∀ z, V z → ¬H z → ∃ x, A x ∧ H (z ⊞ x))
    (hadd : ∀ w x, A w → ¬H w → A x → ¬H x → ¬H (x ⊞ w) → A (x ⊞ w)) :
    ∃ m : Nat, 2 ≤ m ∧ m % 2 = 0 ∧
      ∀ t, T t → t ≠ zero r → card (fun x => A x ∧ H (t ⊞ x)) = m := by
  let B (t x : Word r) := A x ∧ H (t ⊞ x)
  have outside {s u : Word r} (hs : T s) (hs0 : s ≠ zero r) (hsu : H (s ⊞ u)) :
      ¬H u := fun hu => hs0 (hdisj s (by
        have := hH.add_mem hsu hu
        simpa [plus_assoc] using this) hs)
  have le (s t : Word r) (hs : T s) (hs0 : s ≠ zero r) (ht : T t) (ht0 : t ≠ zero r) :
      card (B s) ≤ card (B t) := by
    by_cases h : s = t
    · rw [h]; exact Nat.le_refl _
    have hst := hT.add_mem hs ht
    have hst0 : s ⊞ t ≠ zero r := fun hz => h (by
      have := congrArg (· ⊞ t) hz; simpa [plus_assoc] using this)
    have hnot : ¬H (s ⊞ t) := fun hw => hst0 (hdisj _ hw hst)
    obtain ⟨w, hwA, hwH⟩ := hocc _ (hTV _ hst) hnot
    apply card_inject (fun x => x ⊞ w) _ (fun x y _ _ => (plus_cancel_right x y w).mp)
    rintro x ⟨hx, hxs⟩
    have htx : H (t ⊞ (x ⊞ w)) := by
      have := hH.add_mem hxs hwH
      rwa [show (s ⊞ x) ⊞ ((s ⊞ t) ⊞ w) = t ⊞ (x ⊞ w) by
        funext i; simp only [plus_apply]
        cases s i <;> cases x i <;> cases t i <;> cases w i <;> rfl] at this
    exact ⟨hadd _ _ hwA (outside hst hst0 hwH) hx (outside hs hs0 hxs)
      (outside ht ht0 htx), htx⟩
  by_cases h : ∃ t, T t ∧ t ≠ zero r
  · obtain ⟨t, ht, ht0⟩ := h
    obtain ⟨x, hx⟩ := hocc _ (hTV _ ht) (fun h => ht0 (hdisj t h ht))
    obtain ⟨i, hi⟩ := exists_true_of_ne_zero hv0
    have he := card_split_shift hi (B t) (by
      rintro u ⟨hu, htu⟩
      exact ⟨hp u hu (outside ht ht0 htu), by rw [← plus_assoc]; exact hH.add_mem htu hvH⟩)
    have hpos : 0 < card (B t) := card_pos.mpr ⟨x, hx⟩
    exact ⟨card (B t), by omega, by omega, fun s hs hs0 =>
      Nat.le_antisymm (le s t hs hs0 ht ht0) (le t s ht ht0 hs hs0)⟩
  · exact ⟨2, Nat.le_refl _, rfl, fun t ht ht0 => (h ⟨t, ht, ht0⟩).elim⟩

/-- Core single-step structural lemma for `diffOp` at a maximizer `v`. -/
private theorem step_structure {r : Nat} {V : Code r} (hV : Linear V)
    (a : Word r → Int) (ha0 : a (zero r) = 0)
    (hAV : ∀ u, a u ≠ 0 → V u)
    (hspan : ∀ u, V u ↔ span (fun x => a x ≠ 0) u)
    (hpos : 0 < dim V) :
    let A := fun u => a u ≠ 0
    let H_of := fun v => span (fun u => diffOp a v a u ≠ 0)
    ∃ v : Word r, A v ∧
      (∀ w, A w → dim (H_of w) ≤ dim (H_of v)) ∧
      (∀ w, A w → ¬H_of v w →
        dim (H_of w) = dim (H_of v) ∧ ¬H_of w v ∧
        (∀ z, adjoin (H_of v) w z ↔ adjoin (H_of w) v z)) ∧
      (∀ w x, A w → ¬H_of v w → A x → ¬H_of v x → ¬H_of v (x ⊞ w) → A (x ⊞ w)) ∧
      (∀ x, A x → ¬H_of v x → A (x ⊞ v)) ∧
      (∀ z, V z → ¬H_of v z → ∃ x, A x ∧ H_of v (z ⊞ x)) ∧
      H_of v v ∧ (∀ z, H_of v z → V z) := by
  intro A H_of
  have hAne : ∃ u, A u := by
    apply Classical.byContradiction
    intro h
    have hV0 : ∀ u, V u → u = zero r := by
      intro u hu
      have hs := (hspan u).mp hu
      clear hu
      induction hs with
      | zero => rfl
      | mem hp => exact (h ⟨_, hp⟩).elim
      | add _ _ ih1 ih2 => rw [ih1, ih2, plus_self]
    have := (dim_eq_zero_iff hV).mpr hV0
    omega
  have hwl_ne : wlist A ≠ [] := by
    intro h
    obtain ⟨u, hu⟩ := hAne
    have : u ∈ wlist A := mem_wlist.mpr hu
    rw [h] at this
    exact List.not_mem_nil this
  obtain ⟨v, hv_mem, hv_max⟩ := exists_max_in_list (wlist A) hwl_ne (fun w => dim (H_of w))
  have hvA : A v := mem_wlist.mp hv_mem
  have hv_max' : ∀ w, A w → dim (H_of w) ≤ dim (H_of v) :=
    fun w hw => hv_max w (mem_wlist.mpr hw)
  have hH_mem_self : ∀ w, A w → H_of w w := fun _ => diffSpan_self ha0
  have hH_sub_V : ∀ w, A w → ∀ z, H_of w z → V z := fun _ => diffSpan_sub hV hAV
  have hH_lin : ∀ w, Linear (H_of w) := fun w => linear_span _
  have hswap : ∀ w, A w → ¬H_of v w →
      dim (H_of w) = dim (H_of v) ∧ ¬H_of w v ∧
      (∀ z, adjoin (H_of v) w z ↔ adjoin (H_of w) v z) := by
    intro w hw hwnH
    have hsupp : ∀ u, diffOp a v a u ≠ 0 → adjoin (H_of w) v u := by
      intro u hu
      have huH : H_of v u := span.mem hu
      have huwnH : ¬H_of v (u ⊞ w) := fun h => hwnH (by
        have := (hH_lin v).add_mem huH h
        rwa [← plus_assoc, plus_self, zero_plus] at this)
      have h0 : diffOp a v a (u ⊞ w) = 0 :=
        Classical.byContradiction fun h => huwnH (span.mem h)
      have hcomm : diffOp a v (diffOp a w a) u ≠ 0 := by
        rw [diffOp_comm]
        change diffOp a v a u - isign (a w) * diffOp a v a (u ⊞ w) ≠ 0
        rw [h0, Int.mul_zero, Int.sub_zero]
        exact hu
      change diffOp a w a u - isign (a v) * diffOp a w a (u ⊞ v) ≠ 0 at hcomm
      by_cases h1 : diffOp a w a u = 0
      · have h2 : diffOp a w a (u ⊞ v) ≠ 0 := by
          intro h2
          rw [h1, h2, Int.mul_zero, Int.sub_zero] at hcomm
          exact hcomm rfl
        exact Or.inr (span.mem h2)
      · exact Or.inl (span.mem h1)
    have hHv_sub : ∀ z, H_of v z → adjoin (H_of w) v z :=
      span_le ((hH_lin w).adjoin v) hsupp
    have hadj_sub : ∀ z, adjoin (H_of v) w z → adjoin (H_of w) v z := by
      rintro z (hz | hz)
      · exact hHv_sub z hz
      · have h1 := hHv_sub (z ⊞ w) hz
        have h2 : adjoin (H_of w) v w := Or.inl (hH_mem_self w hw)
        have h3 := ((hH_lin w).adjoin v).add_mem h1 h2
        simpa [plus_assoc] using h3
    have hdim1 : dim (adjoin (H_of v) w) = dim (H_of v) + 1 :=
      dim_adjoin_of_not_mem (hH_lin v) hwnH
    have hdim2 : dim (adjoin (H_of v) w) ≤ dim (adjoin (H_of w) v) :=
      dim_mono ((hH_lin v).adjoin w) ((hH_lin w).adjoin v) hadj_sub
    have hdim3 : dim (adjoin (H_of w) v) ≤ dim (H_of w) + 1 :=
      dim_adjoin_le (hH_lin w) v
    have hdim4 : dim (H_of w) ≤ dim (H_of v) := hv_max' w hw
    have hdimw : dim (H_of w) = dim (H_of v) := by omega
    have hvnotw : ¬H_of w v := by
      intro hvHw
      have heq : dim (adjoin (H_of w) v) = dim (H_of w) :=
        dim_unique ((hH_lin w).adjoin v) (by
          rw [card_eq (adjoin_eq_self (hH_lin w) hvHw), card_eq_pow_dim (hH_lin w)])
      omega
    have hadj_eq : ∀ z, adjoin (H_of v) w z ↔ adjoin (H_of w) v z :=
      eq_of_sub_dim_eq ((hH_lin v).adjoin w) ((hH_lin w).adjoin v) hadj_sub (by omega)
    exact ⟨hdimw, hvnotw, hadj_eq⟩
  have hcoset_add : ∀ w x, A w → ¬H_of v w → A x → ¬H_of v x → ¬H_of v (x ⊞ w) → A (x ⊞ w) := by
    intro w x hw hwnH hx hxnH hxwnH
    have hxnotHw : ¬H_of w x := by
      intro hxHw
      have hadj : adjoin (H_of v) w x := ((hswap w hw hwnH).2.2 x).mpr (Or.inl hxHw)
      rcases hadj with h1 | h2
      · exact hxnH h1
      · exact hxwnH h2
    have h0 : diffOp a w a x = 0 := Classical.byContradiction fun h => hxnotHw (span.mem h)
    unfold diffOp at h0
    intro hxw0
    rw [hxw0, Int.mul_zero, Int.sub_zero] at h0
    exact hx h0
  have hpair_v : ∀ x, A x → ¬H_of v x → A (x ⊞ v) := fun _ => diffSpan_pair
  -- Occupied cosets plus H_of v form a linear subspace Q containing A, hence Q = V.
  let Q : Code r := fun z => H_of v z ∨ ∃ x, A x ∧ H_of v (z ⊞ x)
  have hQlin : Linear Q := by
    refine ⟨Or.inl (hH_lin v).zero_mem, ?_⟩
    rintro z₁ z₂ (h1 | ⟨x, hxA, h1⟩) (h2 | ⟨w, hwA, h2⟩)
    · exact Or.inl ((hH_lin v).add_mem h1 h2)
    · right
      refine ⟨w, hwA, ?_⟩
      have := (hH_lin v).add_mem h1 h2
      rwa [← plus_assoc] at this
    · right
      refine ⟨x, hxA, ?_⟩
      have := (hH_lin v).add_mem h1 h2
      rwa [show (z₁ ⊞ x) ⊞ z₂ = (z₁ ⊞ z₂) ⊞ x by
        funext i; simp only [plus_apply]; cases z₁ i <;> cases z₂ i <;> cases x i <;> rfl] at this
    · by_cases hxH : H_of v x
      · have hz1 : H_of v z₁ := by
          have := (hH_lin v).add_mem h1 hxH; simpa [plus_assoc] using this
        right
        refine ⟨w, hwA, ?_⟩
        have := (hH_lin v).add_mem hz1 h2; rwa [← plus_assoc] at this
      · by_cases hwH : H_of v w
        · have hz2 : H_of v z₂ := by
            have := (hH_lin v).add_mem h2 hwH; simpa [plus_assoc] using this
          right
          refine ⟨x, hxA, ?_⟩
          have := (hH_lin v).add_mem h1 hz2
          rwa [show (z₁ ⊞ x) ⊞ z₂ = (z₁ ⊞ z₂) ⊞ x by
            funext i; simp only [plus_apply]; cases z₁ i <;> cases z₂ i <;> cases x i <;> rfl] at this
        · by_cases hxwH : H_of v (x ⊞ w)
          · left
            have h3 := (hH_lin v).add_mem ((hH_lin v).add_mem h1 h2) hxwH
            rwa [show ((z₁ ⊞ x) ⊞ (z₂ ⊞ w)) ⊞ (x ⊞ w) = z₁ ⊞ z₂ by
              funext i; simp only [plus_apply]
              cases z₁ i <;> cases z₂ i <;> cases x i <;> cases w i <;> rfl] at h3
          · right
            refine ⟨x ⊞ w, hcoset_add w x hwA hwH hxA hxH hxwH, ?_⟩
            have h3 := (hH_lin v).add_mem h1 h2
            rwa [show (z₁ ⊞ x) ⊞ (z₂ ⊞ w) = (z₁ ⊞ z₂) ⊞ (x ⊞ w) by
              funext i; simp only [plus_apply]
              cases z₁ i <;> cases z₂ i <;> cases x i <;> cases w i <;> rfl] at h3
  have hVQ : ∀ z, V z → Q z := fun z hz =>
    span_le hQlin (fun x hx => Or.inr ⟨x, hx, by rw [plus_self]; exact (hH_lin v).zero_mem⟩) z
      ((hspan z).mp hz)
  have hocc : ∀ z, V z → ¬H_of v z → ∃ x, A x ∧ H_of v (z ⊞ x) := by
    intro z hzV hznH
    rcases hVQ z hzV with h1 | h2
    · exact (hznH h1).elim
    · exact h2
  exact ⟨v, hvA, hv_max', hswap, hcoset_add, hpair_v, hocc, hH_mem_self v hvA, hH_sub_V v hvA⟩


/-- Restriction at an arbitrary occupied point. The estimate counts
only the support in the difference span. No maximality is used. -/
theorem pivot_restriction {r : Nat} {V H : Code r} (hV : Linear V)
    (a : Word r → Int) (ha0 : a (zero r) = 0)
    (hAV : ∀ u, a u ≠ 0 → V u)
    {v : Word r} (hvA : a v ≠ 0)
    (hH_def : H = span (fun u => diffOp a v a u ≠ 0))
    (hvH : H v) (hHV : ∀ z, H z → V z)
    {E : Nat} (hE : ∀ lam : Word r, -(E : Int) ≤ charSum a lam) :
    ∃ (V' : Code r) (a' : Word r → Int),
      Linear V' ∧ a' (zero r) = 0 ∧
      (∀ u, a' u ≠ 0 → V' u) ∧
      (∀ u, V' u ↔ span (fun x => a' x ≠ 0) u) ∧

      dim V' + 1 = dim H ∧
      card (fun u => a' u ≠ 0) + 1 ≤ card (fun u => a u ≠ 0 ∧ H u) ∧
      (∀ lam, -(E : Int) + isign (a v) * a v ≤ charSum a' lam) ∧
      gramRank a ≤ gramRank a' + 2 := by
  have hH : Linear H := by rw [hH_def]; exact linear_span _
  have hv0 : v ≠ zero r := fun h => hvA (h ▸ ha0)
  obtain ⟨i, hvi⟩ := exists_true_of_ne_zero hv0
  let U0 : Code r := cut V [i]
  have hU0 : Linear U0 := hV.cut [i]
  let a' : Word r → Int := fun u => if U0 u ∧ u ≠ zero r then diffOp a v a u else 0
  let A' : Word r → Prop := fun u => a' u ≠ 0
  let V' : Code r := span A'
  have hV' : Linear V' := linear_span A'
  have ha'0 : a' (zero r) = 0 := by simp [a']
  have hV'_sub_U0 : ∀ u, V' u → U0 u := span_le hU0 (fun u hu => by
    by_cases h : U0 u ∧ u ≠ zero r
    · exact h.1
    · exfalso; exact hu (by simp [a', h]))
  have hV'_sub_H : ∀ u, V' u → H u := span_le hH (fun u hu => by
    by_cases h : U0 u ∧ u ≠ zero r
    · rw [hH_def]; apply span.mem; simpa [A', a', h] using hu
    · exfalso; exact hu (by simp [a', h]))
  have hv_not_V' : ¬V' v := fun h => by
    have := (hV'_sub_U0 v h).2 i (by simp)
    rw [hvi] at this
    exact Bool.noConfusion this
  have hH_eq_adj : ∀ u, H u ↔ adjoin V' v u := by
    intro u
    constructor
    · intro hu
      have hsub : ∀ z, H z → adjoin V' v z := by
        rw [hH_def]
        apply span_le (hV'.adjoin v)
        intro z hz
        have hzV : V z := hHV z (by rw [hH_def]; exact span.mem hz)
        by_cases hz0 : z = zero r
        · exact Or.inl (hz0 ▸ hV'.zero_mem)
        · by_cases hzv : z = v
          · exact hzv ▸ mem_adjoin_self hV' v
          · cases hzi : z i
            · left
              apply span.mem
              have hU : U0 z := ⟨hzV, by simp [hzi]⟩
              simpa [A', a', hU, hz0] using hz
            · right
              apply span.mem
              have hzv0 : z ⊞ v ≠ zero r := fun h => hzv (by
                have := congrArg (· ⊞ v) h; simpa [plus_assoc] using this)
              have hU : U0 (z ⊞ v) := ⟨hV.add_mem hzV (hAV v hvA), by simp [hzi, hvi]⟩
              have hdzv : diffOp a v a (z ⊞ v) ≠ 0 := by
                rw [diffOp_shift]
                intro h0
                have := congrArg (fun t => (-isign (a v)) * t) h0
                rw [← Int.mul_assoc, Int.neg_mul_neg, isign_sq, Int.one_mul, Int.mul_zero] at this
                exact hz this
              simpa [A', a', hU, hzv0] using hdzv
      exact hsub u hu
    · rintro (hu | hu)
      · exact hV'_sub_H u hu
      · have := hH.add_mem (hV'_sub_H _ hu) hvH; simpa [plus_assoc] using this
  have hdim_V' : dim V' + 1 = dim H := by
    have := dim_adjoin_of_not_mem hV' hv_not_V'
    have hcard : dim H = dim (adjoin V' v) :=
      dim_unique hH (by rw [card_eq hH_eq_adj, card_eq_pow_dim (hV'.adjoin v)])
    omega
  -- Count A' vs A ∩ H \ {v}
  let f : Word r → Word r := fun u => if a u ≠ 0 then u else u ⊞ v
  have hf_into : ∀ u, A' u → (a (f u) ≠ 0 ∧ H (f u) ∧ f u ≠ v) := by
    intro u hu
    have hU : U0 u ∧ u ≠ zero r := Classical.byContradiction fun h => hu (by simp [a', h])
    have hd : diffOp a v a u ≠ 0 := by simpa [A', a', hU] using hu
    have huH : H u := by rw [hH_def]; exact span.mem hd
    have hui : u i = false := hU.1.2 i (by simp)
    by_cases hau : a u = 0
    · have hauv : a (u ⊞ v) ≠ 0 := by
        unfold diffOp at hd
        intro h0; rw [hau, h0, Int.mul_zero, Int.sub_zero] at hd; exact hd rfl
      have huvH : H (u ⊞ v) := hH.add_mem huH hvH
      have huv_ne_v : u ⊞ v ≠ v := fun h => hU.2 (by
        have := congrArg (· ⊞ v) h; simpa [plus_assoc] using this)
      have hfu : f u = u ⊞ v := by simp [f, hau]
      rw [hfu]
      exact ⟨hauv, huvH, huv_ne_v⟩
    · have hfu : f u = u := by simp [f, hau]
      rw [hfu]
      refine ⟨hau, huH, fun huv => ?_⟩
      rw [huv] at hui; rw [hvi] at hui; exact Bool.noConfusion hui
  have hf_inj : ∀ u₁ u₂, A' u₁ → A' u₂ → f u₁ = f u₂ → u₁ = u₂ := by
    intro u₁ u₂ hu₁ hu₂ heq
    have hU₁ : U0 u₁ := (Classical.byContradiction fun h => hu₁ (by dsimp only [a']; exact if_neg h) : U0 u₁ ∧ _).1
    have hU₂ : U0 u₂ := (Classical.byContradiction fun h => hu₂ (by dsimp only [a']; exact if_neg h) : U0 u₂ ∧ _).1
    have hi₁ : u₁ i = false := hU₁.2 i (by simp)
    have hi₂ : u₂ i = false := hU₂.2 i (by simp)
    dsimp only [f] at heq
    by_cases h1 : a u₁ ≠ 0 <;> by_cases h2 : a u₂ ≠ 0
    · rwa [if_pos h1, if_pos h2] at heq
    · rw [if_pos h1, if_neg h2] at heq
      have := congrFun heq i
      simp [hi₁, hi₂, hvi] at this
    · rw [if_neg h1, if_pos h2] at heq
      have := congrFun heq i
      simp [hi₁, hi₂, hvi] at this
    · rw [if_neg h1, if_neg h2] at heq
      exact (plus_cancel_right u₁ u₂ v).mp heq
  have hcard_A' : card A' + 1 ≤ card (fun u => a u ≠ 0 ∧ H u) := by
    have h1 := card_inject (P := A') (Q := fun u => a u ≠ 0 ∧ H u ∧ u ≠ v) f hf_into hf_inj
    have hsplit : card (fun u => a u ≠ 0 ∧ H u) =
        card (fun u => a u ≠ 0 ∧ H u ∧ u ≠ v) + card (fun u => u = v) := by
      apply card_split
      · intro u
        by_cases huv : u = v
        · subst huv; simp [hvA, hvH]
        · simp [huv]
      · intro u ha hb; exact ha.2.2 hb
    rw [card_single] at hsplit
    omega
  have hchar : ∀ lam' : Word r, charSum a (if bsign (dot lam' v) = -isign (a v) then lam' else lam' ⊞ unit i) =
      -(isign (a v) * a v) + charSum a' lam' := by
    intro lam'
    let lam := if bsign (dot lam' v) = -isign (a v) then lam' else lam' ⊞ unit i
    have hlam_v : bsign (dot lam v) = -isign (a v) := by
      dsimp only [lam]
      by_cases h : bsign (dot lam' v) = -isign (a v)
      · rw [if_pos h]; exact h
      · rw [if_neg h, dot_add, dot_unit, hvi]
        unfold bsign isign at h ⊢
        by_cases hposa : 0 < a v
        · simp only [hposa, ↓reduceIte] at h ⊢
          cases hd : dot lam' v <;> simp [hd] at h ⊢
        · simp only [hposa, ↓reduceIte] at h ⊢
          cases hd : dot lam' v <;> simp [hd] at h ⊢
    have hlam_U0 : ∀ u, U0 u → dot lam u = dot lam' u := by
      intro u hu
      have hui : u i = false := hu.2 i (by simp)
      dsimp only [lam]
      split
      · rfl
      · rw [dot_add, dot_unit, hui, Bool.xor_false]
    unfold charSum
    rw [sumInt_split (fun u => u i = false)]
    have h2 : sumInt (fun x => @ite Int (¬x i = false) (@instDecidableNot _ (Classical.propDecidable _)) (a x * bsign (dot lam x)) 0) =
        sumInt (fun u => if u i = false then a (u ⊞ v) * bsign (dot lam (u ⊞ v)) else 0) := by
      rw [← sumInt_shift v (fun x => @ite Int (¬x i = false) (@instDecidableNot _ (Classical.propDecidable _)) (a x * bsign (dot lam x)) 0)]
      apply sumInt_congr
      intro u
      cases hui : u i <;> simp [hui, hvi]
    have h1eq : sumInt (fun x => @ite Int (x i = false) (Classical.propDecidable _) (a x * bsign (dot lam x)) 0) =
        sumInt (fun u => if u i = false then a u * bsign (dot lam u) else 0) :=
      sumInt_congr fun u => by by_cases h : u i = false <;> simp [h]
    have hterm : ∀ u,
        (if u i = false then a u * bsign (dot lam u) else 0) +
        (if u i = false then a (u ⊞ v) * bsign (dot lam (u ⊞ v)) else 0) =
        (if u = zero r then -(isign (a v) * a v) else 0) + a' u * bsign (dot lam' u) := by
      intro u
      by_cases hu0 : u = zero r
      · subst hu0
        have hz0 : (zero r) i = false := rfl
        simp only [hz0, ↓reduceIte, ha0, Int.zero_mul, zero_plus, hlam_v, ha'0, Int.add_zero,
          Int.zero_add]
        rw [Int.mul_neg, Int.mul_comm]
      · by_cases huV : V u
        · cases hui : u i
          · have hU : U0 u := ⟨huV, by simp [hui]⟩
            have hcond : U0 u ∧ u ≠ zero r := ⟨hU, hu0⟩
            simp only [↓reduceIte, hu0, Int.zero_add]
            dsimp only [a']
            rw [if_pos hcond]
            unfold diffOp
            rw [dot_add_right, bsign_xor, hlam_v, hlam_U0 u hU, Int.sub_mul]
            have hmul : a (u ⊞ v) * (bsign (dot lam' u) * -isign (a v)) =
                -(isign (a v) * a (u ⊞ v) * bsign (dot lam' u)) := by
              rw [Int.mul_neg, Int.mul_neg, Int.mul_comm (bsign (dot lam' u)) (isign (a v)),
                ← Int.mul_assoc, Int.mul_comm (a (u ⊞ v)) (isign (a v))]
            rw [hmul]; omega
          · simp only [Bool.true_eq_false, ↓reduceIte, hu0, Int.add_zero]
            have hnU : ¬U0 u := fun h => by have := h.2 i (by simp); rw [hui] at this; exact Bool.noConfusion this
            simp [a', hnU]
        · have hau : a u = 0 := Classical.byContradiction fun h => huV (hAV u h)
          have hauv : a (u ⊞ v) = 0 := Classical.byContradiction fun h => huV (by
            have := hV.add_mem (hAV _ h) (hAV v hvA); simpa [plus_assoc] using this)
          have hnU : ¬U0 u := fun h => huV h.1
          simp [hu0, hau, hauv, a', hnU]
    calc sumInt (fun x => @ite Int (x i = false) (Classical.propDecidable _) (a x * bsign (dot lam x)) 0) +
            sumInt (fun x => @ite Int (¬x i = false) (@instDecidableNot _ (Classical.propDecidable _)) (a x * bsign (dot lam x)) 0)
        = sumInt (fun u => if u i = false then a u * bsign (dot lam u) else 0) +
            sumInt (fun u => if u i = false then a (u ⊞ v) * bsign (dot lam (u ⊞ v)) else 0) :=
          congr (congrArg (· + ·) h1eq) h2
      _ = sumInt (fun u => (if u i = false then a u * bsign (dot lam u) else 0) +
            (if u i = false then a (u ⊞ v) * bsign (dot lam (u ⊞ v)) else 0)) :=
          (sumInt_add _ _).symm
      _ = sumInt (fun u => (if u = zero r then -(isign (a v) * a v) else 0) +
            a' u * bsign (dot lam' u)) := sumInt_congr hterm
      _ = -(isign (a v) * a v) + sumInt (fun u => a' u * bsign (dot lam' u)) := by
          rw [sumInt_add, sumInt_single]
  refine ⟨V', a', hV', ha'0, fun u hu => span.mem hu, fun _ => Iff.rfl,
    hdim_V', hcard_A', ?_, ?_⟩
  · intro lam'
    have hc := hchar lam'
    have hge := hE (if bsign (dot lam' v) = -isign (a v) then lam' else lam' ⊞ unit i)
    omega
  · apply gramRank_restrict hvi
    intro u
    by_cases hu : V u
    · have hiff : U0 u ↔ u i = false := by simp [U0, cut, hu]
      simp only [a', hiff, diffOp]
      split
      · unfold isign; split <;> omega
      · rfl
    · have hau : a u = 0 := Classical.byContradiction fun h => hu (hAV u h)
      have hauv : a (u ⊞ v) = 0 := Classical.byContradiction fun h => hu (by
        have := hV.add_mem (hAV _ h) (hAV v hvA)
        simpa [plus_assoc] using this)
      simp [a', U0, cut, hu, hau, hauv]

/-- At a maximizing pivot, either the rank drops by one, there are at
least four points per nonzero quotient class, or the support splits off
a punctured subspace of constant coefficient parity. -/
theorem excess_step {r : Nat} {V : Code r} (hV : Linear V)
    (a : Word r → Int) (ha0 : a (zero r) = 0)
    (hAV : ∀ u, a u ≠ 0 → V u)
    (hspan : ∀ u, V u ↔ span (fun x => a x ≠ 0) u)
    {E : Nat} (hE : ∀ lam, -(E : Int) ≤ charSum a lam) (hpos : 0 < dim V) :
    ∃ (V' : Code r) (a' : Word r → Int) (d : Nat),
      Linear V' ∧ a' (zero r) = 0 ∧
      (∀ u, a' u ≠ 0 → V' u) ∧
      (∀ u, V' u ↔ span (fun x => a' x ≠ 0) u) ∧
      dim V' + d = dim V ∧ 1 ≤ d ∧ 1 ≤ E ∧
      card (fun u => a' u ≠ 0) + (2 ^ d - 1) ≤ card (fun u => a u ≠ 0) ∧
      (∀ lam, -((E - 1 : Nat) : Int) ≤ charSum a' lam) ∧
      gramRank a ≤ gramRank a' + 2 ∧
      (d = 1 ∨
       card (fun u => a' u ≠ 0) + 1 + 4 * (2 ^ (d - 1) - 1) ≤ card (fun u => a u ≠ 0) ∨
       ∃ U : Code r, Linear U ∧ dim U = d ∧ 2 ≤ d ∧
        (∀ u, U u → u ≠ zero r → a u ≠ 0) ∧
        (∃ z : Int, ∀ u, U u → u ≠ zero r → a u % 2 = z % 2) ∧
        let W := span (fun x => a x ≠ 0 ∧ ¬U x)
        (∀ u, U u → W u → u = zero r) ∧ addSub U W = V) := by
  obtain ⟨v, hvA, _, hswap, hcoset_add, hpair_v, hocc, hvH, hHV⟩ :=
    step_structure hV a ha0 hAV hspan hpos
  dsimp only at hswap hcoset_add hpair_v hocc hvH hHV
  let H := span (fun u => diffOp a v a u ≠ 0)
  have hH : Linear H := linear_span _
  let d := 1 + (dim V - dim H)
  obtain ⟨V', a', hV', ha'0, hA'V', hspan', hdim', hcard', hchar', hgram⟩ :=
    pivot_restriction hV a ha0 hAV hvA rfl hvH hHV hE
  change dim V' + 1 = dim H at hdim'
  change card (fun u => a' u ≠ 0) + 1 ≤ card (fun u => a u ≠ 0 ∧ H u) at hcard'
  have hle := dim_mono hH hV hHV
  have hdpos : 1 ≤ d := by unfold d; omega
  have hE_ge1 : 1 ≤ E := by
    obtain ⟨lam, hlt⟩ := charSum_neg ha0 hvA
    have := hE lam
    omega
  obtain ⟨T, hT, hTV, hHT_disj, hHT_sum⟩ := exists_complement hH hV hHV
  have hdimT : dim T = d - 1 := by
    have h1 := dim_addSub_add_dim_interSub hH hT
    have hadd : dim (addSub H T) = dim V :=
      dim_unique (hH.addSub hT) (by rw [card_eq hHT_sum, card_eq_pow_dim hV])
    have hinter : dim (interSub H T) = 0 :=
      (dim_eq_zero_iff (hH.interSub hT)).mpr fun x hx => hHT_disj x hx.1 hx.2
    unfold d
    omega
  have hcardT : card T = 2 ^ (d - 1) := by rw [card_eq_pow_dim hT, hdimT]
  have hv0 : v ≠ zero r := fun h => hvA (h ▸ ha0)
  obtain ⟨m, hm, hmeven, hsize⟩ :=
    regular_fibres hH hT hTV hHT_disj hvH hv0 hpair_v hocc hcoset_add
  have hout := coset_count hH hT hAV hHT_disj hHT_sum hsize
  rw [hcardT] at hout
  have hsplitA : card (fun u => a u ≠ 0) =
      card (fun u => a u ≠ 0 ∧ H u) + card (fun u => a u ≠ 0 ∧ ¬H u) := by
    apply card_split
    · intro u; by_cases h : H u <;> simp [h]
    · intro u ha hb; exact hb.2 ha.2
  have hpow_eq : 2 ^ (1 + (dim V - dim H)) - 1 = 1 + 2 * (2 ^ (dim V - dim H) - 1) := by
    have h1 : 1 ≤ 2 ^ (dim V - dim H) := Nat.one_le_two_pow
    have h2 : 2 ^ (1 + (dim V - dim H)) = 2 * 2 ^ (dim V - dim H) := by
      rw [Nat.add_comm, Nat.pow_succ, Nat.mul_comm]
    omega
  change 2 ^ d - 1 = 1 + 2 * (2 ^ (dim V - dim H) - 1) at hpow_eq
  have hpow : d - 1 = dim V - dim H := by unfold d; omega
  rw [← hpow] at hpow_eq
  refine ⟨V', a', d, hV', ha'0, hA'V', hspan', by unfold d; omega, hdpos, hE_ge1,
    ?_, ?_, hgram, ?_⟩
  · have := Nat.mul_le_mul_right (2 ^ (d - 1) - 1) hm
    omega
  · intro lam
    have := hchar' lam
    have := isign_mul_pos hvA
    omega
  by_cases hd : d = 1
  · exact .inl hd
  right
  by_cases hm2 : m ≠ 2
  · have := Nat.mul_le_mul_right (2 ^ (d - 1) - 1) (show 4 ≤ m by omega)
    exact .inl (by omega)
  right
  have hm2' : m = 2 := by omega
  subst m
  have hcoset_pair : ∀ x y, a x ≠ 0 → ¬H x → a y ≠ 0 → H (x ⊞ y) → y = x ∨ y = x ⊞ v := by
    intro x y hxA hxnH hyA hxyH
    obtain ⟨hx_h, t, hh, ht, rfl⟩ := (hHT_sum x).mpr (hAV x hxA)
    have ht0 : t ≠ zero r := fun h => hxnH (by rwa [h, plus_zero])
    have htxH : H (t ⊞ (hx_h ⊞ t)) := by
      rwa [show t ⊞ (hx_h ⊞ t) = hx_h by
        funext i; simp only [plus_apply]; cases hx_h i <;> cases t i <;> rfl]
    have htyH : H (t ⊞ y) := by
      have := hH.add_mem htxH hxyH
      rwa [show (t ⊞ (hx_h ⊞ t)) ⊞ ((hx_h ⊞ t) ⊞ y) = t ⊞ y by
        funext i; simp only [plus_apply]; cases hx_h i <;> cases t i <;> cases y i <;> rfl] at this
    have hne : hx_h ⊞ t ≠ (hx_h ⊞ t) ⊞ v := fun h => hv0 (by
      have := congrArg (plus (hx_h ⊞ t)) h
      rw [plus_self, ← plus_assoc, plus_self, zero_plus] at this
      exact this.symm)
    have hsub : ∀ u, (u = hx_h ⊞ t ∨ u = (hx_h ⊞ t) ⊞ v) → (a u ≠ 0 ∧ H (t ⊞ u)) := by
      rintro u (rfl | rfl)
      · exact ⟨hxA, htxH⟩
      · exact ⟨hpair_v _ hxA hxnH, by rw [← plus_assoc]; exact hH.add_mem htxH hvH⟩
    have h2 : card (fun u => u = hx_h ⊞ t ∨ u = (hx_h ⊞ t) ⊞ v) = 2 := by
      rw [card_split (P := fun u => u = hx_h ⊞ t) (Q := fun u => u = (hx_h ⊞ t) ⊞ v)
        (fun _ => Iff.rfl) (by rintro _ rfl h; exact hne h), card_single, card_single]
    exact subset_eq_of_card_eq hsub (by rw [h2, hsize t ht ht0]) y ⟨hyA, htyH⟩
  let U : Code r := fun u => u = zero r ∨ u = v ∨ (a u ≠ 0 ∧ ¬H u)
  have hU : Linear U := by
    refine ⟨Or.inl rfl, ?_⟩
    intro x y hx hy
    rcases hx with hx0 | hxv | ⟨hxA, hxnH⟩
    · rw [hx0, zero_plus]; exact hy
    · rw [hxv]
      rcases hy with hy0 | hyv | ⟨hyA, hynH⟩
      · rw [hy0, plus_zero]; exact Or.inr (Or.inl rfl)
      · rw [hyv]; exact Or.inl (plus_self v)
      · right; right
        refine ⟨by rw [plus_comm]; exact hpair_v y hyA hynH, fun h => hynH ?_⟩
        have := hH.add_mem hvH h; simpa [← plus_assoc] using this
    · rcases hy with hy0 | hyv | ⟨hyA, hynH⟩
      · rw [hy0, plus_zero]; exact Or.inr (Or.inr ⟨hxA, hxnH⟩)
      · rw [hyv]; right; right
        refine ⟨hpair_v x hxA hxnH, fun h => hxnH ?_⟩
        have := hH.add_mem h hvH; simpa [plus_assoc] using this
      · by_cases hxyH : H (x ⊞ y)
        · rcases hcoset_pair x y hxA hxnH hyA hxyH with hyx | hyxv
          · rw [hyx]; exact Or.inl (plus_self x)
          · rw [hyxv]; exact Or.inr (Or.inl (by rw [← plus_assoc, plus_self, zero_plus]))
        · exact Or.inr (Or.inr ⟨hcoset_add y x hyA hynH hxA hxnH hxyH, hxyH⟩)
  have hU_sub_V : ∀ u, U u → V u := by
    rintro u (hu0 | huv | ⟨huA, _⟩)
    · rw [hu0]; exact hV.zero_mem
    · rw [huv]; exact hAV v hvA
    · exact hAV u huA
  have hcardU : card U = 2 ^ d := by
    have h1 : card U = card (fun u => u = zero r ∨ u = v) + card (fun u => a u ≠ 0 ∧ ¬H u) := by
      apply card_split
      · intro u; simp [U, or_assoc]
      · rintro u (rfl | rfl) ⟨_, hnH⟩
        · exact hnH hH.zero_mem
        · exact hnH hvH
    have h2 : card (fun u => u = zero r ∨ u = v) = 2 := by
      rw [card_split (P := fun u => u = zero r) (Q := fun u => u = v) (fun _ => Iff.rfl)
        (by rintro _ rfl h; exact hv0 h.symm), card_single, card_single]
    have hpow : 2 ^ d = 2 ^ (d - 1) * 2 := by rw [← Nat.pow_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hdpos]
    have := Nat.two_pow_pos (d - 1)
    omega
  have hdimU : dim U = d := dim_unique hU hcardU
  have hfull : ∀ u, U u → u ≠ zero r → a u ≠ 0 := by
    rintro u (rfl | rfl | ⟨hu, _⟩) hn
    · exact (hn rfl).elim
    · exact hvA
    · exact hu
  have hparity : ∀ u, U u → u ≠ zero r → a u % 2 = a v % 2 := by
    rintro u (rfl | rfl | ⟨hu, hn⟩) hu0
    · exact (hu0 rfl).elim
    · rfl
    · have hvu : diffOp a u a v = 0 := Classical.byContradiction fun h =>
        (hswap u hu hn).2.1 (.mem h)
      have huv : diffOp a v a u = 0 := Classical.byContradiction fun h => hn (.mem h)
      unfold diffOp isign at hvu huv
      rw [plus_comm] at hvu
      split at hvu <;> split at huv <;> omega
  refine ⟨U, hU, hdimU, by omega, hfull, ⟨a v, hparity⟩, ?_⟩
  have hex_w : ∃ w, a w ≠ 0 ∧ ¬H w := card_pos.mp (by
    rw [hout]
    have : 2 ^ 1 ≤ 2 ^ (d - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega)
  obtain ⟨w, hwA, hwnH⟩ := hex_w
  have hvnotHw := (hswap w hwA hwnH).2.1
  let Hw := span (fun u => diffOp a w a u ≠ 0)
  intro W
  have hW : Linear W := linear_span _
  have hWsub : ∀ x, W x → interSub H Hw x := by
    apply span_le (hH.interSub (linear_span _))
    rintro x ⟨hxA, hxU⟩
    have hxH : H x := Classical.byContradiction fun h => hxU (.inr (.inr ⟨hxA, h⟩))
    have hxv : x ≠ v := fun h => hxU (.inr (.inl h))
    refine ⟨hxH, ?_⟩
    apply span.mem
    have hxw_not_A : a (x ⊞ w) = 0 := by
      apply Classical.byContradiction
      intro hxwA
      have hHdiff : H (w ⊞ (x ⊞ w)) := by
        rwa [show w ⊞ (x ⊞ w) = x by
          funext i; simp only [plus_apply]; cases x i <;> cases w i <;> rfl]
      rcases hcoset_pair w (x ⊞ w) hwA hwnH hxwA hHdiff with h1 | h2
      · have hx0 : x = zero r := by
          have := congrArg (· ⊞ w) h1; simpa [plus_assoc] using this
        exact hxA (hx0 ▸ ha0)
      · have : x = v := by
          have := congrArg (· ⊞ w) h2
          rw [plus_assoc, plus_self, plus_zero] at this
          rw [plus_comm w v, plus_assoc, plus_self, plus_zero] at this
          exact this
        exact hxv this
    unfold diffOp
    rw [hxw_not_A, Int.mul_zero, Int.sub_zero]
    exact hxA

  constructor
  · intro x hx hxW
    obtain ⟨hxH, hxHw⟩ := hWsub x hxW
    rcases hx with rfl | rfl | ⟨_, hxnot⟩
    · rfl
    · exact (hvnotHw hxHw).elim
    · exact (hxnot hxH).elim
  · funext z
    apply propext
    constructor
    · rintro ⟨x, y, hx, hy, rfl⟩
      exact hV.add_mem (hU_sub_V x hx) (hHV y (hWsub y hy).1)
    · intro hz
      apply span_le (hU.addSub hW) _ z ((hspan z).mp hz)
      intro u hu
      by_cases h : U u
      · exact ⟨u, zero r, h, hW.zero_mem, by simp⟩
      · exact ⟨zero r, u, hU.zero_mem, .mem ⟨hu, h⟩, by simp⟩

/-- Lemma 3.1 (inequality part): every nonzero signed function on `V` admits a partition
`d_1 + ... + d_j = dim V` with `j ≤ E` and `∑ (2^{d_i} - 1) ≤ |supp a|`. -/
theorem excess_partition_pos {r : Nat} {V : Code r} (hV : Linear V)
    (a : Word r → Int) (ha0 : a (zero r) = 0)
    (hAV : ∀ u, a u ≠ 0 → V u)
    (hspan : ∀ u, V u ↔ span (fun x => a x ≠ 0) u)
    {E : Nat} (hE : ∀ lam : Word r, -(E : Int) ≤ charSum a lam) :
    ∃ ds : List Nat, (∀ d ∈ ds, 0 < d) ∧ ds.length ≤ E ∧ ds.sum = dim V ∧
      (ds.map fun d => 2 ^ d - 1).sum ≤ card (fun u => a u ≠ 0) := by
  by_cases hpos : 0 < dim V
  · obtain ⟨V', a', d, hV', ha'0, hA'V', hspan', hdim', hd1, hE1, hcard', hE', _, _⟩ :=
      excess_step hV a ha0 hAV hspan hE hpos
    have hlt : dim V' < dim V := by omega
    obtain ⟨ds, hpos_ds, hlen, hsum, hcard_ds⟩ :=
      excess_partition_pos hV' a' ha'0 hA'V' hspan' hE'
    refine ⟨d :: ds,
      List.forall_mem_cons.mpr ⟨hd1, hpos_ds⟩,
      by simp only [List.length_cons]; omega,
      by simp only [List.sum_cons]; omega, ?_⟩
    simp only [List.map_cons, List.sum_cons]
    omega
  · refine ⟨[], by simp, Nat.zero_le _, by simp; omega, Nat.zero_le _⟩
termination_by dim V

theorem excess_partition {r : Nat} {V : Code r} (hV : Linear V)
    (a : Word r → Int) (ha0 : a (zero r) = 0)
    (hAV : ∀ u, a u ≠ 0 → V u)
    (hspan : ∀ u, V u ↔ span (fun x => a x ≠ 0) u)
    {E : Nat} (hE : ∀ lam : Word r, -(E : Int) ≤ charSum a lam) :
    ∃ ds : List Nat, ds.length ≤ E ∧ ds.sum = dim V ∧
      (ds.map fun d => 2 ^ d - 1).sum ≤ card (fun u => a u ≠ 0) := by
  obtain ⟨ds, _, hds⟩ := excess_partition_pos hV a ha0 hAV hspan hE
  exact ⟨ds, hds⟩

/-- All supporting lines, without any restriction on the magnitudes or signs. -/
theorem excess_line {r : Nat} {V : Code r} (hV : Linear V)
    (a : Word r → Int) (ha0 : a (zero r) = 0)
    (hAV : ∀ u, a u ≠ 0 → V u)
    (hspan : ∀ u, V u ↔ span (fun x => a x ≠ 0) u)
    {E : Nat} (hE : ∀ lam : Word r, -(E : Int) ≤ charSum a lam) (q : Nat) :
    2 ^ q * dim V ≤ card (fun u => a u ≠ 0) + simplexPenalty q * E := by
  obtain ⟨ds, hlen, hsum, hcard⟩ :=
    excess_partition hV a ha0 hAV hspan hE
  have h := (simplex_line_sum q ds).1
  rw [hsum] at h
  exact Nat.le_trans h (Nat.add_le_add hcard (Nat.mul_le_mul_left _ hlen))

/-- The optimal balanced support cost. -/
theorem excess_cost {r : Nat} {V : Code r} (hV : Linear V)
    (a : Word r → Int) (ha0 : a (zero r) = 0)
    (hspan : ∀ u, V u ↔ span (fun x => a x ≠ 0) u)
    {E : Nat} (hE : ∀ lam : Word r, -(E : Int) ≤ charSum a lam) :
    simplexCost (dim V) E ≤ card (fun u => a u ≠ 0) := by
  have h := excess_line hV a ha0 (fun u hu => (hspan u).mpr (.mem hu)) hspan hE (dim V / E)
  rw [← simplexCost_line] at h
  exact Nat.le_of_add_le_add_right h

theorem excess_bound {r : Nat} {V : Code r} (hV : Linear V)
    (a : Word r → Int) (ha0 : a (zero r) = 0)
    (hAV : ∀ u, a u ≠ 0 → V u)
    (hspan : ∀ u, V u ↔ span (fun x => a x ≠ 0) u)
    {E : Nat} (hE : ∀ lam : Word r, -(E : Int) ≤ charSum a lam) :
    8 * dim V ≤ card (fun u => a u ≠ 0) + 17 * E := by
  exact excess_line hV a ha0 hAV hspan hE 3

/-- At equality on a line with `q ≥ 2`, a maximizing pivot splits off a
whole simplex of dimension `q` or `q + 1`. Its complement is spanned by
the remaining support, independently of the signs or magnitudes. -/
theorem excess_pivot {r : Nat} {V : Code r} (hV : Linear V)
    (a : Word r → Int) (ha0 : a (zero r) = 0)
    (hspan : ∀ u, V u ↔ span (fun x => a x ≠ 0) u)
    {q k : Nat} (hq : 2 ≤ q)
    (hE : ∀ lam, -((k + 1 : Nat) : Int) ≤ charSum a lam)
    (heq : 2 ^ q * dim V = card (fun x => a x ≠ 0) + simplexPenalty q * (k + 1)) :
    ∃ U : Code r, Linear U ∧ (dim U = q ∨ dim U = q + 1) ∧
      (∀ u, U u → u ≠ zero r → a u ≠ 0) ∧
      let W := span (fun x => a x ≠ 0 ∧ ¬U x)
      (∀ u, U u → W u → u = zero r) ∧ addSub U W = V := by
  have hAV : ∀ u, a u ≠ 0 → V u := fun u hu => (hspan u).mpr (.mem hu)
  have hpos : 0 < dim V := by
    have := simplexPenalty_pos (q := q) (by omega)
    rw [Nat.mul_succ] at heq
    by_cases h : dim V = 0
    · rw [h, Nat.mul_zero] at heq; omega
    · omega
  obtain ⟨V', a', d, hV', ha'0, hA'V', hspan', hdim', _, _, hcard', hE', _, halt⟩ :=
    excess_step hV a ha0 hAV hspan hE hpos
  have htail := excess_line hV' a' ha'0 hA'V' hspan' hE' q
  rw [Nat.add_sub_cancel] at htail
  have hstep := (simplex_line q d).1
  rw [← hdim', Nat.mul_add, Nat.mul_succ] at heq
  have hd := (simplex_line q d).2.mp (by omega)
  rcases halt with h | h | ⟨U, hU, hdim, _, hfull, _, hrest⟩
  · omega
  · have hpow : 2 ^ d = 2 ^ (d - 1) * 2 := by
      rw [← Nat.pow_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ d)]
    have : 2 ^ 1 ≤ 2 ^ (d - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · exact ⟨U, hU, hdim ▸ hd, hfull, hrest⟩

end
end FJ.BinaryShadows
