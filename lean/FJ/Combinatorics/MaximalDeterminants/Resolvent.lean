import FJ.Combinatorics.MaximalDeterminants.TrialTrace

/-! Quadratic gain for a symmetric perturbation of prescribed or larger
Frobenius norm. No diagonalization or square roots are used. -/

namespace FJ.MaxDet

variable {α : Type} {I : List α} {A : Matrix α α} {t b E T : Rat}

theorem resolvent_scalar (p : 0 < b) (h : b*b ≤ E) (u : b*T ≤ E*E) (v : 0 ≤ t) :
    ∃ r : Rat, (r*r+2*r*t)*E+t*r*r*T ≤ -(t*t)*(b*b)/(1+t*b) := by
  have a := Rat.le_trans (sq_nonneg b) h
  have f : 0 < b+t*E := by have := Rat.mul_nonneg v a; grind
  have l : 0 < 1+t*b := by have := Rat.mul_nonneg v (Rat.le_of_lt p); grind
  let r := -(t*b)/(b+t*E)
  refine ⟨r,?_⟩
  have eq : r*(b+t*E) = -t*b := by unfold r; grind
  have e := Rat.mul_le_mul_of_nonneg_left u (Rat.mul_nonneg v (sq_nonneg r))
  have g : (r*r+2*r*t)*E+t*r*r*T ≤ r*t*E := by
    have := congrArg (fun z : Rat => z*(r*E)) eq
    exact Rat.le_of_mul_le_mul_left (by grind) p
  refine Rat.le_trans g ?_
  apply Rat.le_of_mul_le_mul_right _ l
  rw [Rat.div_mul_cancel (Rat.ne_of_gt l)]
  have z := Rat.mul_le_mul_of_nonneg_left h (Rat.mul_nonneg (sq_nonneg t) (Rat.le_of_lt p))
  have := congrArg (fun z : Rat => z*(t*E*(1+t*b))) eq
  exact Rat.le_of_mul_le_mul_left (by grind) f

theorem cube_for_trial (s : Symmetric A) (p : 0 < b) (h : b*b ≤ energy I I A) :
    b*trCube I A ≤ energy I I A * energy I I A := by
  let E := energy I I A
  have e : 0 ≤ E := energy_nonneg _ _ _
  have f : 0 ≤ E/b := Rat.mul_nonneg e (Rat.le_of_lt (Rat.inv_pos.mpr p))
  have a : E ≤ (E/b)*(E/b) := by
    have v := Rat.mul_le_mul_of_nonneg_left h e
    apply Rat.le_of_mul_le_mul_left _ (Rat.mul_pos p p)
    rw [show b*b*(E/b*(E/b)) = E*E by grind]
    exact Rat.le_trans (by rw [Rat.mul_comm]; exact Rat.le_refl) v
  have := Rat.mul_le_mul_of_nonneg_left (cube_control s f a).2 (Rat.le_of_lt p)
  rwa [show b*(E/b*energy I I A) = energy I I A * energy I I A by unfold E; grind] at this

variable [DecidableEq α]

theorem trial_gain (s : Symmetric A) (n : I.Nodup) (p : 0 < b) (h : b*b ≤ energy I I A)
    (v : 0 ≤ t) : ∃ r : Rat,
    I.length-t*tr I A+t*t*(b*b)/(1+t*b) ≤ trial I I (line A t) δ (line A r) := by
  obtain ⟨r,l⟩ := resolvent_scalar p h (cube_for_trial s p h) v
  refine ⟨r,?_⟩
  rw [path_trial s n]; grind

end FJ.MaxDet
