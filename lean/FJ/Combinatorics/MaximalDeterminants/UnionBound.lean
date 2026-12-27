import FJ.Combinatorics.MaximalDeterminants.LocalDeficit

/-! Counting the exceptional assignments in both orientations. -/

namespace FJ.MaxDet

noncomputable def tick (p : Prop) : Rat := by
  classical
  exact if p then 1 else 0

theorem tick_yes {p : Prop} (h : p) : tick p = 1 := if_pos h
theorem tick_no {p : Prop} (h : ¬ p) : tick p = 0 := if_neg h
theorem tick_nn {p : Prop} : 0 ≤ tick p := by unfold tick; split <;> decide
theorem tick_le {p : Prop} : tick p ≤ 1 := by unfold tick; split <;> decide
theorem tick_union {p q : Prop} : tick (p ∨ q) ≤ tick p + tick q := by
  unfold tick; split <;> split <;> split <;> grind

variable {α β γ η : Type}

theorem tick_cover {T : List α} {p : Prop} {f : α → Prop}
    (h : p → ∃ i ∈ T, f i) : tick p ≤ total T (fun i => tick (f i)) := by
  by_cases a : p
  · obtain ⟨i,u,v⟩ := h a
    have e := term_le_total (f := fun i => tick (f i)) (fun _ _ => tick_nn) u
    rwa [tick_yes a,← tick_yes v]
  rw [tick_no a]; exact total_nonneg fun _ _ => tick_nn

theorem Draw.union (P : Draw α) (T : List β) (f : α → β → Prop) {p : α → Prop} {b : Rat}
    (h : ∀ x, P.possible x → p x → ∃ i ∈ T, f x i)
    (u : ∀ i ∈ T, P.avg (fun x => tick (f x i)) ≤ b) :
    P.avg (fun x => tick (p x)) ≤ T.length*b := by
  have v := P.mono fun x hx => tick_cover (h x hx)
  rw [P.sum] at v
  exact Rat.le_trans v (by rw [← total_const]; exact total_mono u)

def bitsDraw (n : Nat) : Draw Bits :=
  ⟨fun x => x.length = n,cube n,cube_const n,cube_add n,bits_scaled n,fun h => cube_mono h⟩

namespace Recovery.Grid

variable [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq η]
  {q : Grid α β γ η} {w b : Rat} {h a M : Nat}

theorem Valid.union (g : q.Valid w b) (small : 1000*(h : Rat)*a*w ≤ q.n) (M : Nat) :
    cube q.count (fun x => tick (¬ q.Good a h M x)) ≤
      messageCount q.n q.K.length a h M*(99/100 : Rat)^q.n := by
  refine Rat.le_trans ((bitsDraw q.count).union (q.candidates a h M)
    (fun x y => q.rank a y x ≤ q.n/3) (b := (99/100 : Rat)^q.n) ?_ ?_) ?_
  · intro x _ v
    exact Classical.byContradiction fun c =>
      v fun i hi => by have : ¬ q.rank a i x ≤ q.n/3 := fun e => c ⟨i,hi,e⟩; omega
  · intro y hy
    refine Rat.le_trans (cube_mono ?_) (g.fail hy small)
    intro x _
    unfold tick; split <;> simp_all <;> grind
  exact Rat.mul_le_mul_of_nonneg_right
    (Rat.natCast_le_natCast.mpr (admissible_length _ _ _ _ _ _ _ g.square))
    (Rat.pow_nonneg (by grind))

def BothGood (q : Grid α β γ η) (a h M : Nat) (x : Bits) : Prop :=
  q.Good a h M x ∧ q.turn.Good a h M x

def codeCount (q : Grid α β γ η) (a h M : Nat) :=
  messageCount q.n q.K.length a h M + messageCount q.n q.G.length a h M

theorem Valid.both (g : q.Valid w b) (small : 1000*(h : Rat)*a*w ≤ q.n) (M : Nat) :
    cube q.count (fun x => tick (¬ q.BothGood a h M x)) ≤
      q.codeCount a h M*(99/100 : Rat)^q.n := by
  have t := g.union small M
  have eq : q.turn.n = q.n := g.square.symm
  have l := g.transposed.union (by rw [eq]; exact small) M
  rw [eq,show q.turn.count = q.count from List.length_map _] at l
  have u := cube_mono (n := q.count) fun x _ =>
    tick_union (p := ¬ q.Good a h M x) (q := ¬ q.turn.Good a h M x)
  rw [cube_add] at u
  rw [show (fun x => tick (¬q.BothGood a h M x)) =
    (fun x => tick (¬ q.Good a h M x ∨ ¬ q.turn.Good a h M x)) by
      funext; unfold BothGood; congr 1; apply propext; grind, codeCount,Rat.natCast_add]
  change cube _ _ ≤ (messageCount q.n q.K.length a h M +
    (messageCount q.n q.turn.K.length a h M : Rat))*(99/100 : Rat)^q.n
  grind

end Recovery.Grid
end FJ.MaxDet
