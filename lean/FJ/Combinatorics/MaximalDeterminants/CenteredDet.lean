import FJ.Combinatorics.MaximalDeterminants.CenteredNorm

/-! Exact determinant ratio after removing the constant rank-one term. -/

namespace FJ.MaxDet

variable {α β γ : Type} {I : List α} {J : List β} {Z : Matrix α β}
  {n R : Rat} [DecidableEq α]

def flatBase (n : Rat) : Matrix α α := fun i j => n*δ i j+1

theorem Centered.cancel (g : Centered I J Z R) (h : n+I.length = R) {i j : α}
    (hi : i ∈ I) (hj : j ∈ I) : mm I (flatBase n) (gram J Z) i j = n*δ i j := by
  rw [mm,total_congr (g := fun k => n*(δ i k*δ j k) + δ j k -
      R⁻¹*(n*δ i k + 1)) (by
        intro k hk; rw [flatBase,g.gramEq k hk j hj,δ_symm k j]; grind),
    total_sub,total_add,mul_total,mul_total,total_add,mul_total,total_δ g.rows hi,
    total_const,δ_symm j i]
  have z (i : α) (hi : i ∈ I) : total I (δ i) = 1 := by
    simpa [Rat.mul_one] using total_δ g.rows hi (fun _ => 1)
  rw [z i hi,z j hj]
  have := g.pos
  grind

omit [DecidableEq α] in
theorem mm_scale (J : List β) (c : Rat) (A : Matrix α β) (B : Matrix β γ) :
    mm J (fun i j => c*A i j) B = (fun i j => c*mm J A B i j) := by
  funext i j; simp only [mm,Rat.mul_assoc,mul_total]

omit [DecidableEq α] in
theorem mm_scale_r (J : List β) (c : Rat) (A : Matrix α β) (B : Matrix β γ) :
    mm J A (fun i j => c*B i j) = (fun i j => c*mm J A B i j) := by
  funext i j
  rw [mm,mm,← mul_total]
  exact total_congr fun _ _ => by grind

theorem Centered.update [DecidableEq β] (g : Centered I J Z R) (h : n+I.length = R)
    (A : Matrix α α) (k : Rat) :
    det (fun i j => flatBase n i j+n*k*A i j) I =
      det (flatBase n) I * det (line (sandwich I Z A) k) J := by
  let D := fun i j => δ i j + mm J Z (mm I (transpose Z) (fun i j => k*A i j)) i j
  have t : det D I = det (line (sandwich I Z A) k) J := by
    unfold D
    rw [sylvester g.rows g.cols,mm_assoc,mm_scale,mm_scale_r]
    rfl
  rw [← t,det,det,det,← minor_mm I g.rows _ _ _ _ rfl]
  apply minor_congr
  intro i hi j hj
  unfold D
  simp only [mm_add_right,mm_right_id g.rows _ _ hj]
  rw [← mm_assoc J I Z,← mm_assoc]
  have a : mm I (mm I (flatBase n) (gram J Z)) (fun i j => k*A i j) i j = n*k*A i j := by
    rw [mm,total_congr (g := fun x => δ i x * (n*k*A x j))
      (fun x hx => by rw [g.cancel h hi hx]; grind),total_δ g.rows hi]
  rw [← a]; rfl

end FJ.MaxDet
