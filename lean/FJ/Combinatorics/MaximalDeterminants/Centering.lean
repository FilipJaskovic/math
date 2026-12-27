import FJ.Combinatorics.MaximalDeterminants.BarbaStability

/-! A rational rectangular square root of the inverse rank-one correction.
It consists of selected rows of a centering projection. -/

namespace FJ.MaxDet

variable {α β : Type} {I : List α} {J : List β} {Z : Matrix α β}
  {v R : Rat} [DecidableEq α]

structure Centered (I : List α) (J : List β) (Z : Matrix α β) (R : Rat) : Prop where
  rows : I.Nodup
  cols : J.Nodup
  pos : 0 < R
  gramEq : ∀ i ∈ I, ∀ j ∈ I, gram J Z i j = δ i j - R⁻¹

def centering (R : Rat) (i : α) (j : α ⊕ β) :=
  (match j with | .inl k => δ i k | .inr _ => 0) - R⁻¹

theorem centering_rows (d : I.Nodup) (e : J.Nodup) (f : (I.length : Rat)+J.length = R)
    (p : 0 < R) : Centered I (tagged I J) (centering R) R := by
  refine ⟨d,tagged_nodup d e,p,?_⟩
  intro i hi j hj
  rw [gram,mm,total_tagged]
  have z (i : α) (hi : i ∈ I) : total I (δ i) = 1 := by
    simpa [Rat.mul_one] using total_δ d hi (fun _ => 1)
  have a : total I (fun k => centering (β := β) R i (.inl k)*transpose (centering (β := β) R) (.inl k) j) =
      δ i j - 2*R⁻¹ + I.length*(R⁻¹*R⁻¹) := by
    rw [total_congr (g := fun k => δ i k * δ j k - R⁻¹*δ i k - R⁻¹*δ j k + R⁻¹*R⁻¹)
        (by intro k _; simp only [centering,transpose]; grind),
      total_add,total_sub,total_sub,total_δ d hi,mul_total,mul_total,z i hi,z j hj,total_const,
      δ_symm j i]; grind
  rw [a,total_congr (g := fun _ => R⁻¹*R⁻¹) (by intro k _; simp only [centering,transpose]; grind),
    total_const]
  have := congrArg (fun x : Rat => x*(R⁻¹*R⁻¹)) f
  grind

theorem Barba.Shape.frame {W : Matrix α β} (g : Barba.Shape I J W v) :
    Centered I (tagged I (List.range (I.length-1))) (centering (2*v-1)) (2*v-1) := by
  have t := g.large
  have a := g.row_size
  have l : 1 ≤ I.length := Rat.natCast_le_natCast.mp (by rw [Rat.natCast_ofNat,a]; grind)
  apply centering_rows g.rows List.nodup_range _ (by grind)
  rw [List.length_range,← Rat.natCast_add,Nat.add_sub_assoc l _ |>.symm]
  have u := congrArg (fun m : Nat => (m : Rat))
    (show I.length+I.length-1+1 = I.length+I.length by omega)
  simp only [Rat.natCast_add,Rat.natCast_ofNat,a] at u; grind

end FJ.MaxDet
