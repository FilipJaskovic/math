import FJ.Combinatorics.MaximalDeterminants.BandLink

/-! The interaction between two changes of sign. No orthogonality is needed. -/

namespace FJ.MaxDet

variable {α β : Type} {I : List α} {J : List β} {H R : Matrix α β}
  {p q : α × β} {x y : Rat}

def switchPart (H R : Matrix α β) : Matrix α β := fun i j => (H i j-R i j)/2

def switches (I : List α) (J : List β) (H R : Matrix α β) :=
  (pairs I J).filter (fun p => decide (H p.1 p.2 ≠ R p.1 p.2))

theorem mem_switches : p ∈ switches I J H R ↔
    p.1 ∈ I ∧ p.2 ∈ J ∧ H p.1 p.2 ≠ R p.1 p.2 := by simp [switches,and_assoc]

theorem switch_options (a : Sign x) (b : Sign y) :
    (x-y)/2 = 0 ∨ (x-y)/2 = -y := by
  unfold Sign at a b; grind

theorem switched (h : Signs H I J) (r : Signs R I J) (u : p ∈ switches I J H R) :
    switchPart H R p.1 p.2 = -R p.1 p.2 ∧ Sign (switchPart H R p.1 p.2) := by
  obtain ⟨i,j,t⟩ := mem_switches.mp u
  have := h p.1 i p.2 j
  have := r p.1 i p.2 j
  unfold Sign switchPart at *; grind

/-- Entries outside the set of changes have zero weight. -/
theorem sum_switches {f : α × β → Rat}
    (z : ∀ p ∈ pairs I J, switchPart H R p.1 p.2 = 0 → f p = 0) :
    total (pairs I J) f = total (switches I J H R) f := by
  suffices v : ∀ T ⊆ pairs I J, total T f =
      total (T.filter (fun p => decide (H p.1 p.2 ≠ R p.1 p.2))) f from v _ (by simp)
  intro T
  induction T with
  | nil => simp
  | cons p T ih =>
    intro h
    obtain ⟨t,u⟩ := List.cons_subset.mp h
    by_cases w : H p.1 p.2 = R p.1 p.2
    · simp [w,z p t (by unfold switchPart; grind),ih u,Rat.zero_add]
    simp [w,ih u]

theorem switch_energy (h : Signs H I J) (r : Signs R I J) :
    energy I J (switchPart H R) = (switches I J H R).length := by
  let D := switchPart H R
  let f (p : α × β) := D p.1 p.2 * D p.1 p.2
  rw [show energy I J (switchPart H R) = total (pairs I J) f from (total_pairs I J f).symm,
    sum_switches (H := H) (R := R) (by intro p _ e; unfold f D; rw [e,Rat.zero_mul]),
    total_congr (g := fun _ => 1) (fun _ u => (switched h r u).2.square),total_const,Rat.mul_one]

def interaction (D R : Matrix α β) (p q : α × β) :=
  D p.1 p.2 * R q.1 p.2 * (D q.1 q.2 * R p.1 q.2) -
  2 * (D p.1 p.2 * D q.1 p.2 * (D p.1 q.2 * D q.1 q.2))

theorem interaction_sign (h : Signs H I J) (r : Signs R I J)
    (u : p ∈ switches I J H R) (v : q ∈ switches I J H R) :
    Sign (interaction (switchPart H R) R p q) := by
  have s := (switched h r u).2
  have t := (switched h r v).2
  obtain ⟨i,j,_⟩ := mem_switches.mp u
  obtain ⟨k,l,_⟩ := mem_switches.mp v
  have w := (s.mul (r _ k _ j)).mul (t.mul (r _ i _ l))
  have a : switchPart H R q.1 p.2 = 0 ∨ switchPart H R q.1 p.2 = -R q.1 p.2 :=
    switch_options (h _ k _ j) (r _ k _ j)
  have b : switchPart H R p.1 q.2 = 0 ∨ switchPart H R p.1 q.2 = -R p.1 q.2 :=
    switch_options (h _ i _ l) (r _ i _ l)
  unfold interaction Sign
  unfold Sign at w
  rcases a with a|a <;> rcases b with b|b <;> rw [a,b] <;> grind

theorem interaction_line (h : Signs H I J) (r : Signs R I J)
    (u : p ∈ switches I J H R) (v : q ∈ switches I J H R)
    (c : p.1 = q.1 ∨ p.2 = q.2) : interaction (switchPart H R) R p q = -1 := by
  obtain ⟨s,t⟩ := switched h r u
  obtain ⟨a,b⟩ := switched h r v
  have z := (t.mul b).square
  obtain ⟨i,j⟩ := p
  obtain ⟨k,l⟩ := q
  simp only at c z s a
  unfold interaction
  rcases c with e|e <;> subst_vars <;> simp only <;> rw [s,a] at * <;> grind

end FJ.MaxDet
