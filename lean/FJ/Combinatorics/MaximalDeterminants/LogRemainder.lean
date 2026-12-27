import FJ.Combinatorics.MaximalDeterminants.CenteredDet

/-! A two-sided cubic expansion with a dimension-free quartic error. -/

namespace FJ.MaxDet

variable {α : Type} [DecidableEq α] {I : List α} {A : Matrix α α}

theorem log_inverse_small (d : I.Nodup) (h : energy I I A ≤ 1/16) :
    LogLE (det (addId A) I)⁻¹ (2*energy I I A-tr I A) := by
  obtain ⟨q,f,_⟩ := small_pivots d h
  have v := LogLE.prod_le (L := pivots (addId A) I) (f := fun x => x⁻¹)
    (g := fun x => x⁻¹-1) (fun _ hx => LogLE.tangent (Rat.inv_pos.mpr (q.pivots_pos _ hx)))
  have g : (fun x : Rat => x⁻¹) = fun x => (id x)⁻¹ := rfl
  rw [g,prod_reciprocal (f := id) (fun _ hx => q.pivots_pos _ hx),q.pivot_product] at v
  apply v.weaken
  unfold lowerSum at f
  rw [total_sub] at f ⊢
  grind

theorem det_plus_minus (s : Symmetric A) (d : I.Nodup) :
    det (addId A) I * det (line A (-1)) I = det (line (gram I A) (-1)) I := by
  rw [det,det,det,← minor_mm I d _ _ _ _ rfl]
  apply minor_congr
  intro i hi j hj
  rw [addId,gram,s.transposed]
  unfold addM line
  simp only [mm_add_left,mm_add_right,mm_scale_r,mm_left_id d _ hi,mm_right_id d _ _ hj]
  grind

theorem log_cubic_error (s : Symmetric A) (d : I.Nodup) (h : energy I I A ≤ 1/16) :
    LogLE (det (addId A) I) (cubicTrace I A) ∧
    LogLE (det (addId A) I)⁻¹ (2*energy I I A*energy I I A-cubicTrace I A) := by
  have y := cubic_det s d (small_pivots d h).1
  refine ⟨y,?_⟩
  let B := fun i j => (-1:Rat)*A i j
  let C := fun i j => (-1:Rat)*gram I A i j
  have f : energy I I B = energy I I A := by unfold B; rw [energy_scaled]; grind
  have c : energy I I C ≤ energy I I A*energy I I A := by
    have e : OpBound I I A (energy I I A) := gain_bound _ _ _
    have := e.gram
    rw [s.transposed] at this
    unfold C; rw [energy_scaled]; grind
  have l := mul_mono (energy_nonneg _ _ _) (energy_nonneg _ _ _) h h
  have g := cubic_det (A := B) (fun i j => by unfold B; rw [s i j]) d (small_pivots d (by rwa [f])).1
  have u := log_inverse_small d (A := C) (by grind)
  have e := g.mul u
  change LogLE (det (line A (-1)) I * (det (line (gram I A) (-1)) I)⁻¹) _ at e
  have hb : 0 < det (line A (-1)) I := g.pos
  rw [← det_plus_minus s d,Rat.inv_mul_rev,← Rat.mul_assoc,
    Rat.mul_inv_cancel _ (Rat.ne_of_gt hb),Rat.one_mul] at e
  apply e.weaken
  have t : tr I B = -tr I A := by unfold B tr; rw [mul_total]; grind
  have k : tr I C = -energy I I A := by unfold C energy tr; rw [mul_total]; grind
  have j : trCube I B = -trCube I A := by unfold B; rw [cube_scaled]; grind
  unfold cubicTrace; rw [t,f,j,k]; grind

end FJ.MaxDet
