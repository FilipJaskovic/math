import FJ.Combinatorics.MaximalDeterminants.CropSize

/-! A direct obstruction to repair when few columns remain. -/

namespace FJ.MaxDet.Recovery

theorem short_size {r s n k u t : Rat} (a : 999*n ≤ 1000*r) (d : 5*s ≤ n)
    (p : 0 < s) (h : 0 ≤ u) (l : r*s-k*n ≤ u) (m : 2*k*k*k ≤ n*(t*t))
    (g : 16*n*(t*t)*s ≤ u*u) : 2*s*s ≤ u := by
  have v := Rat.le_of_lt p
  by_cases z : 2*k ≤ s
  · have := Rat.mul_le_mul_of_nonneg_right a v
    have := Rat.mul_le_mul_of_nonneg_right d v
    have := Rat.mul_le_mul_of_nonneg_right z (show 0 ≤ n by grind)
    grind
  have c : s ≤ 2*k := by grind
  have y := mul_mono (sq_nonneg s) v (mul_mono v v c c) c
  have := Rat.mul_le_mul_of_nonneg_right m v
  have := Rat.mul_le_mul_of_nonneg_right y v
  have b : 0 ≤ 2*s*s := by have := sq_nonneg s; grind
  by_cases r : 2*s*s ≤ u
  · exact r
  have := Rat.mul_lt_mul_of_pos_right (show u < 2*s*s by grind) (show 0 < 2*s*s by grind)
  have := Rat.mul_le_mul_of_nonneg_left (show u ≤ 2*s*s by grind) h
  grind

variable {α β : Type} [DecidableEq α] {I R E : List α} {J C L : List β} {S X : Matrix α β}
  {n b k t : Rat} {B : Nat}

theorem Edit.short (e : Edit I J S n b R E C L X k)
    (p : 0 < C.length) (d : 5*(C.length : Rat) ≤ n)
    (f : (B : Rat) ≤ k*n) (l : k*n < B+1) (m : 2*k*k*k ≤ n*(t*t))
    (a : 16*n*(t*t)*C.length ≤ leftAfter R.length C.length B * leftAfter R.length C.length B)
    (D : α → Rat) : 8*n*(t*t) ≤ gramError R C X D := by
  let u := leftAfter R.length C.length B
  have h : 0 ≤ u := Rat.natCast_nonneg
  have c := Rat.natCast_pos.mpr p
  have z := short_size (r := R.length) (by have := e.rsize; have := e.bounds; have := e.pos; grind)
    d c h (by have := leftAfter_lower R.length C.length B; unfold u; grind) m a
  have y := erasure_lower e.dr e.kept e.integral (e.rounded l) D
  change u*(u-C.length*(C.length : Rat)) ≤ C.length * gramError R C X D at y
  have := Rat.mul_le_mul_of_nonneg_right z h
  exact Rat.le_of_mul_le_mul_right (by unfold u at *; grind) c

end FJ.MaxDet.Recovery
