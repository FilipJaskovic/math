import FJ.Combinatorics.MaximalDeterminants.LogPartition

/-! A trace and Frobenius norm bound for the determinant of a symmetric
positive matrix. Equality is possible for a positive rank-one perturbation. -/

namespace FJ.MaxDet

variable {α : Type} [DecidableEq α] {I : List α} {A : Matrix α α} {t d b : Rat}

theorem log_path_step (s : Symmetric A) (n : I.Nodup) (p : PD (addId A) I)
    (u : 0 < b) (h : b*b ≤ energy I I A) (l : 0 ≤ t) (v : 0 < d) (r : t+d ≤ 1) :
    LogLE (det (line A (t+d)) I / det (line A t) I)
      (d*tr I A-d*t*(b*b)/(1+t*b)) := by
  have q := path_pd s n p (show 0 ≤ t+d by grind) r
  by_cases a : t = 0
  · have g := q.log_trace (s.line _)
    rw [path_trace] at g
    rw [a,line_zero,det_id n]
    rw [a] at g
    rw [show det (line A (0+d)) I/1 = det (line A (0+d)) I by grind]; exact g.weaken (by grind)
  have f : 0 < t := by grind
  have e := Rat.le_of_lt (div_pos v f)
  obtain ⟨z,k⟩ := trial_gain s n u h l
  have g := (path_bound n A d f).log n (s.line _) (s.line _)
    (path_pd s n p l (by grind)) q e (line A z)
  have c := Rat.mul_le_mul_of_nonneg_left k e
  have x : d/t*(I.length-t*tr I A+t*t*(b*b)/(1+t*b)) =
      d/t*I.length-(d*tr I A-d*t*(b*b)/(1+t*b)) := by grind
  rw [x] at c
  exact g.weaken (by grind)

theorem frobenius_log (s : Symmetric A) (n : I.Nodup) (p : PD (addId A) I)
    (u : 0 < b) (h : b*b ≤ energy I I A) :
    LogLE (det (addId A) I / (1+b)) (tr I A-b) := by
  let f := fun t => det (line A t) I / (1+t*b)
  have pos (t : Rat) (l : 0 ≤ t) : 0 < 1+t*b := by
    have := Rat.mul_nonneg l (Rat.le_of_lt u); grind
  have z : f 0 = 1 := by unfold f; rw [line_zero,det_id n]; grind
  have a (t) (l : 0 ≤ t) (r : t ≤ 1) : 0 < f t :=
    div_pos (path_pd s n p l r).det_pos (pos _ l)
  have e : LogLE (f 1) (1*(tr I A-b)-0*(tr I A-b)) := by
    apply log_join (g := fun t => t*(tr I A-b)) (C := b*b) z a
    intro t d l v r
    have w := (log_path_step s n p u h l v r).mul (scalar_step u l v)
    have ht := pos _ l
    have hd := pos (t+d) (by grind)
    have hv := (path_pd s n p l (by grind)).det_pos
    rw [show f (t+d) / f t =
      det (line A (t+d)) I / det (line A t) I * ((1+t*b)/(1+(t+d)*b)) by unfold f; grind]
    have eq : d*t*(b*b)/(1+t*b) - -d*b/(1+t*b) = d*b := by grind only
    exact w.weaken (by grind only)
  unfold f at e
  rw [line_one,Rat.one_mul] at e
  exact e.weaken (by grind)

end FJ.MaxDet
