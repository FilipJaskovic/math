import FJ.Combinatorics.MaximalDeterminants.NearIdentity

/-! Two-sided rational estimates. -/

namespace FJ.MaxDet

def AbsLe (x a : Rat) := -a ≤ x ∧ x ≤ a

variable {α β : Type} {x y a b c : Rat}

theorem AbsLe.nonneg (h : AbsLe x a) : 0 ≤ a := by unfold AbsLe at h; grind
theorem AbsLe.self (h : 0 ≤ a) : AbsLe a a := by unfold AbsLe; grind
theorem AbsLe.zero (h : 0 ≤ a) : AbsLe 0 a := by unfold AbsLe; grind
theorem AbsLe.neg (h : AbsLe x a) : AbsLe (-x) a := by unfold AbsLe at *; grind
theorem AbsLe.mono (h : AbsLe x a) (e : a ≤ b) : AbsLe x b := by unfold AbsLe at *; grind
theorem AbsLe.add (h : AbsLe x a) (g : AbsLe y b) : AbsLe (x+y) (a+b) := by
  unfold AbsLe at *; grind
theorem AbsLe.sub (h : AbsLe x a) (g : AbsLe y b) : AbsLe (x-y) (a+b) := by
  unfold AbsLe at *; grind

theorem AbsLe.mul (h : AbsLe x a) (g : AbsLe y b) : AbsLe (x*y) (a*b) := by
  unfold AbsLe at *
  have plus := Rat.mul_nonneg (show 0 ≤ a+x by grind) (show 0 ≤ b+y by grind)
  have minus := Rat.mul_nonneg (show 0 ≤ a-x by grind) (show 0 ≤ b-y by grind)
  have left := Rat.mul_nonneg (show 0 ≤ a+x by grind) (show 0 ≤ b-y by grind)
  have right := Rat.mul_nonneg (show 0 ≤ a-x by grind) (show 0 ≤ b+y by grind)
  grind

theorem AbsLe.div (h : AbsLe x a) (p : 0 < c) : AbsLe (x/c) (a/c) := by
  rw [Rat.div_def,Rat.div_def]
  exact h.mul (.self (Rat.le_of_lt (Rat.inv_pos.mpr p)))

theorem AbsLe.square (h : AbsLe x a) : x*x ≤ a*a := (h.mul h).2

theorem AbsLe.total {I : List α} {f g : α → Rat} (h : ∀ i ∈ I, AbsLe (f i) (g i)) :
    AbsLe (total I f) (total I g) := by
  have t := total_mono fun i hi => (h i hi).1
  have z : FJ.MaxDet.total I (fun i => -g i) = - FJ.MaxDet.total I g := by
    rw [total_congr (g := fun i => (-1)*g i) (fun _ _ => by grind),mul_total]; grind
  rw [z] at t
  exact ⟨t,total_mono fun i hi => (h i hi).2⟩

theorem Sign.absLe (h : Sign x) : AbsLe x 1 := by unfold Sign at h; unfold AbsLe; grind

theorem AbsLe.mm {J : List β} {A : Matrix α β} {B : Matrix β α} {i j : α}
    (h : ∀ k ∈ J, AbsLe (A i k) a) (g : ∀ k ∈ J, AbsLe (B k j) b) :
    AbsLe (mm J A B i j) (J.length*(a*b)) := by
  rw [← total_const]
  exact AbsLe.total fun k hk => (h k hk).mul (g k hk)

theorem AbsLe.energy {I : List α} {J : List β} {A : Matrix α β}
    (h : ∀ i ∈ I, ∀ j ∈ J, AbsLe (A i j) a) :
    energy I J A ≤ I.length*(J.length*(a*a)) := by
  rw [← total_const]
  apply total_mono
  intro i hi
  rw [← total_const]
  exact total_mono fun j hj => (h i hi j hj).square

end FJ.MaxDet
