import FJ.Combinatorics.MaximalDeterminants.FrobeniusLog

/-! A dimension-free stability estimate at the rank-one upper bound.
The perturbation need not be positive semidefinite. -/

namespace FJ.MaxDet

variable {α : Type} [DecidableEq α] {I : List α} {A : Matrix α α} {t b d : Rat}

omit [DecidableEq α] in
theorem larger_square (p : 0 ≤ t) (h : t*t < b) : ∃ r : Rat, t < r ∧ r*r ≤ b := by
  let c := 1+2*t
  have v : 0 < c := by unfold c; grind
  have u := div_pos (show 0 < b-t*t by grind) v
  let a := min ((b-t*t)/c) 1
  have f : 0 < a ∧ a ≤ (b-t*t)/c ∧ a ≤ 1 := by unfold a; grind
  have z := Rat.mul_le_mul_of_nonneg_right f.2.1 (Rat.le_of_lt v)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt v)] at z
  have := Rat.mul_le_mul_of_nonneg_left f.2.2 (Rat.le_of_lt f.1)
  unfold c at z
  exact ⟨t+a,by grind,by grind⟩

theorem frobenius_tangent (s : Symmetric A) (n : I.Nodup) (p : PD (addId A) I)
    (u : 0 < t) (r : tr I A = t) (q : 0 < b) (h : b*b ≤ energy I I A)
    (loss : LogLE ((1+t) / det (addId A) I) d) : t*(b-t) ≤ (1+t)*d := by
  have gt := p.det_pos
  have pt : 0 < 1+t := by grind
  have pb : 0 < 1+b := by grind
  have a := (frobenius_log s n p q h).mul loss
  have z := a.mul (LogLE.tangent (div_pos pb pt))
  rw [show det (addId A) I/(1+b)*((1+t)/det (addId A) I)*((1+b)/(1+t)) = 1 by grind] at z
  have f := Rat.mul_nonneg (Rat.le_of_lt pt) z.unit
  rw [r,show (1+t)*(t-b+d+((1+b)/(1+t)-1)) =
    (1+t)*d-t*(b-t) by grind] at f
  grind

theorem rank_one_stability (s : Symmetric A) (n : I.Nodup) (p : PD (addId A) I)
    (u : 0 < t) (r : tr I A = t) (nn : 0 ≤ d)
    (loss : LogLE ((1+t) / det (addId A) I) d) :
    energy I I A ≤ (t+(1+t)*d/t)*(t+(1+t)*d/t) := by
  have y := Rat.mul_nonneg (show 0 ≤ 1+t by grind) nn
  have g : 0 ≤ (1+t)*d/t := Rat.mul_nonneg y (Rat.le_of_lt (Rat.inv_pos.mpr u))
  by_cases z : energy I I A ≤ (t+(1+t)*d/t)*(t+(1+t)*d/t)
  · exact z
  obtain ⟨b,e,h⟩ := larger_square (t := t+(1+t)*d/t) (by grind) (by grind : _ < energy I I A)
  have := frobenius_tangent s n p u r (by grind) h loss
  have v := Rat.mul_lt_mul_of_pos_right e u
  rw [Rat.add_mul,Rat.div_mul_cancel (Rat.ne_of_gt u)] at v
  grind

end FJ.MaxDet
