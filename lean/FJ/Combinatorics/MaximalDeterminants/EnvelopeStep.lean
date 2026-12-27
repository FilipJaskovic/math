import FJ.Combinatorics.MaximalDeterminants.Absolute

/-! Scalar estimates for a rank-one entrywise bound under elimination. -/

namespace FJ.MaxDet

def detRemainder (b : Rat) := b*b/(1-b)

variable {a x y z r w p : Rat}

theorem residual_pos (v : 0 ≤ r) (h : w+r < 1) :
    0 < 1-w ∧ r/(1-w) < 1 := by
  have t : 0 < 1-w := by grind
  have g : (1-w)*(1-r/(1-w)) = 1-w-r := by grind
  exact ⟨t,by
    apply Rat.lt_of_mul_lt_mul_left _ (Rat.le_of_lt t)
    grind⟩

theorem residual_bound (v : 0 ≤ r) (h : w+r < 1) (le : 1-w ≤ p) :
    1-(w+r) ≤ p*(1-r/(1-w)) := by
  obtain ⟨b,c⟩ := residual_pos v h
  have := Rat.mul_le_mul_of_nonneg_right le (show 0 ≤ 1-r/(1-w) by grind)
  rwa [show 1-(w+r) = (1-w)*(1-r/(1-w)) by grind]

theorem residual_step (v : 0 ≤ r) (h : w+r < 1) (le : p ≤ 1+w) :
    2*w*r+p*detRemainder (r/(1-w)) ≤ detRemainder (w+r) := by
  obtain ⟨a,b⟩ := residual_pos v h
  have c : 0 < 1-(w+r) := by grind
  have t := Rat.mul_pos a c
  have k : detRemainder (r/(1-w)) * ((1-w)*(1-(w+r))) = r*r := by
    unfold detRemainder; grind
  have j : detRemainder (w+r) * ((1-w)*(1-(w+r))) = (w+r)*(w+r)*(1-w) := by
    unfold detRemainder; grind
  apply Rat.le_of_mul_le_mul_right _ t
  rw [Rat.add_mul,Rat.mul_assoc p,k,j]
  have u := Rat.mul_le_mul_of_nonneg_right le (sq_nonneg r)
  have f := Rat.mul_nonneg (sq_nonneg w)
    (show 0 ≤ 1-w+2*(r*(1-(w+r))) by have := Rat.mul_nonneg v (Rat.le_of_lt c); grind)
  grind

theorem envelope_update (v : 0 ≤ w) (h : w < 1) (le : 1-w ≤ p)
    (e : AbsLe x a) (f : AbsLe y (a*w)) : AbsLe (x-y/p) (a/(1-w)) := by
  have t : 0 < p := by grind
  have c : 0 < 1-w := by grind
  refine (e.sub (f.div t)).mono ?_
  have g := Rat.mul_le_mul_of_nonneg_left le (Rat.mul_nonneg e.nonneg v)
  apply Rat.le_of_mul_le_mul_right _ (Rat.mul_pos t c)
  rw [show (a+a*w/p)*(p*(1-w)) = a*p*(1-w)+a*w*(1-w) by grind,
    show a/(1-w)*(p*(1-w)) = a*p by grind]
  grind

theorem envelope_remainder (h : w+r < 1) (v : 0 ≤ r) (e : AbsLe x w)
    (f : AbsLe (z-y) (detRemainder (r/(1-w)))) (g : AbsLe ((1+x)*y-p) (2*w*r)) :
    AbsLe ((1+x)*z-p) (detRemainder (w+r)) := by
  have q := residual_pos v h
  obtain ⟨l,u⟩ := e
  have t := (AbsLe.self (show 0 ≤ 1+x by grind)).mul f
  have k := (t.add g).mono (by
    rw [Rat.add_comm]
    exact residual_step v h (by grind))
  rw [show (1+x)*(z-y)+((1+x)*y-p) = (1+x)*z-p by grind] at k
  exact k

end FJ.MaxDet
