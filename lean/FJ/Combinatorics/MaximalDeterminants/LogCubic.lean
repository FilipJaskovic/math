import FJ.Combinatorics.MaximalDeterminants.LogPath

/-! A cubic upper bound, valid for every positive rational argument. -/

namespace FJ.MaxDet

def cubic (x : Rat) := x-x*x/2+x*x*x/3

variable {a t d : Rat}

theorem convex_unit (h : 0 < 1+a) (u : 0 ≤ t) (v : t ≤ 1) : 0 < 1+t*a := by
  by_cases z : t = 0
  · rw [z]; grind
  have k := Rat.mul_pos (show 0 < t by grind) h
  grind

theorem cubic_linear (h : 0 < 1+t*a) (u : 0 ≤ t) (p : 0 < d) :
    (1+(t+d)*a)/(1+t*a)-1 ≤ d*a*(1-t*a+(t*a)*(t*a)) := by
  have g := Rat.mul_nonneg (Rat.le_of_lt p)
    (Rat.mul_nonneg u (Rat.mul_nonneg (sq_nonneg t) (sq_nonneg (a*a))))
  let x := d*a*(1-t*a+(t*a)*(t*a))
  have b : (1+(t+d)*a)/(1+t*a) ≤ 1+x := (div_le h).mpr (by unfold x; grind)
  unfold x at b; grind

theorem cubic_step (h : 0 < 1+a) (u : 0 ≤ t) (p : 0 < d) (v : t+d ≤ 1) :
    (1+(t+d)*a)/(1+t*a)-1 ≤ cubic ((t+d)*a)-cubic (t*a) + (3*a*a/2)*d*d := by
  have g := cubic_linear (convex_unit h u (by grind)) u p
  have q := convex_unit h (t := t+d/3) (by grind) (by grind)
  have f := Rat.mul_nonneg (sq_nonneg (d*a)) (Rat.le_of_lt q)
  unfold cubic
  grind

theorem LogLE.cubic_bound (h : 0 < 1+a) : LogLE (1+a) (cubic a) := by
  have z := log_path (f := fun t => 1+t*a) (g := fun t => cubic (t*a))
    (C := 3*a*a/2) (by grind) (fun _ u v => convex_unit h u v)
    (fun _ _ u p v => cubic_step h u p v)
  rw [Rat.one_mul,Rat.zero_mul,show cubic 0 = 0 by unfold cubic; grind] at z
  exact z.weaken (by grind)

theorem LogLE.cubic_pos {p : Rat} (h : 0 < p) : LogLE p (cubic (p-1)) := by
  have z := cubic_bound (a := p-1) (by grind)
  rwa [show 1+(p-1) = p by grind] at z

end FJ.MaxDet
