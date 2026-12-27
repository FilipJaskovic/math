import FJ.Combinatorics.HadamardOrders.Steps

/-! The signed shift commutes with the conference half. -/
namespace Skew.Quartic
open Band Poly Block
set_option linter.unusedSectionVars false

variable {α β : Type} [Index α] [DecidableEq α] [Index β] [DecidableEq β]
  {s : Bool} {a : α → α → Phase} {f : α → α} {w : α → Bool}

structure Rotation (s : Bool) (a : α → α → Phase) (f : α → α) (w : α → Bool) : Prop where
  onto : ∀ i, ∃ j, f j = i
  inj : ∀ i j, f i = f j → i = j
  next : ∀ i j, i ≠ j → a (f i) (f j) = advance s (w i) (w j) (a i j)

def clock (s : Bool) (f : α → α) (w : α → Bool) :=
  packed fun i j => if i = f j then stepBlock s (w j) else 0

theorem clock_left (q : Rotation s a f w) (A : Mat (α × Colour)) (i j : α) :
    atSite (clock s f w * A) (f i) j = stepBlock s (w i) * atSite A i j := by
  rw [site_mul,total_at_one i]
  · simp [clock]
  · intro l ne
    have e : f i ≠ f l := fun e => ne (q.inj i l e).symm
    simp [clock,e]

theorem clock_right (s : Bool) (f : α → α) (w : α → Bool)
    (A : Mat (α × Colour)) (i j : α) :
    atSite (A * clock s f w) i j = atSite A i (f j) * stepBlock s (w j) := by
  rw [site_mul,total_at_one (f j)]
  · simp [clock]
  · intro l ne; simp [clock,ne]

theorem clock_norm (q : Rotation s a f w) : Norm (clock s f w) 1 := by
  apply norm
  have one (A : Mat (α × Colour)) : 1 •ₘ A = A := by ext; simp
  rw [one]
  apply block_ext; intro i j
  obtain ⟨x,rfl⟩ := q.onto i
  rw [clock_left q,site_one]
  by_cases e : j = f x
  · subst j; simp [clock,Mat.ext (unit_step _ _)]
  · simp [clock,e,Ne.symm e]

theorem clock_D (s : Bool) (f : α → α) (w : α → Bool) :
    Comm (clock s f w) (1 ⊗ D) := by
  apply block_ext; intro i j
  rw [site_left,site_right]
  by_cases e : i = f j <;> simp [clock,e,Mat.ext (stepD _ _)]

theorem clock_G (q : Rotation s a f w) : Comm (clock s f w) (conference a) := by
  apply block_ext; intro u j
  obtain ⟨i,rfl⟩ := q.onto u
  rw [clock_left q,clock_right]
  by_cases e : i = j
  · simp [conference,off,e]
  have z : f i ≠ f j := fun h => e (q.inj _ _ h)
  simp [conference,off,e,z,q.next _ _ e]
  exact Mat.ext (stepG _ _ _ _)

theorem comm_rev {T A : Mat α} (g : Norm T 1) (e : Comm T A) : Comm Tᵀ A := by
  unfold Comm at e ⊢
  have h := congrArg (fun M => Tᵀ * M * Tᵀ) e
  have one (B : Mat α) : 1 •ₘ B = B := by ext; simp
  rw [← assoc Tᵀ T,g.cols,one,one_mul,assoc Tᵀ _ Tᵀ,assoc A T,
      g.rows,one,mul_one] at h
  exact h.symm

theorem clock_half (q : Rotation s a f w) (S B : Mat β) :
    Comm (1 ⊗ (clock s f w)ᵀ) (half S B (conference a) (1 ⊗ D)) :=
  ((comm_one _).tensor (comm_rev (clock_norm q) (clock_G q))).add
    ((comm_one _).tensor (comm_rev (clock_norm q) (clock_D s f w)))

end Skew.Quartic
