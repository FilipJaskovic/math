import FJ.Combinatorics.MaximalDeterminants.BarbaSetup
import FJ.Combinatorics.MaximalDeterminants.HalfDifferences

/-! Passage from the Gram matrix to the perturbation of the identity. -/

namespace FJ.MaxDet

variable {α β : Type} {I : List α} {J : List β} {W : Matrix α β}
  {v L : Rat} {A : Matrix α α}

theorem PD.scale (g : PD A I) {c : Rat} (h : 0 < c) : PD (fun i j => c*A i j) I := by
  induction I generalizing A with
  | nil => trivial
  | cons i I ih =>
    rw [pd_cons] at g
    refine ⟨Rat.mul_pos h g.1,(ih g.2).congr ?_⟩
    intro j _ k _
    have := g.1
    unfold schur; grind

namespace Barba

theorem Loss.regular (h : Loss I J W v L) : minor W I J ≠ 0 := by
  have t := LogLE.pos h
  intro z
  rw [z,Rat.zero_mul,Rat.div_def] at t; grind

variable [DecidableEq α]

def scaled (J : List β) (W : Matrix α β) (v : Rat) :=
  fun i j => (v-1)⁻¹*deviation J W v i j

theorem scaled_symm (J : List β) (W : Matrix α β) (v : Rat) : Symmetric (scaled J W v) := by
  intro i j
  unfold scaled deviation; rw [gram_symm J W i j,δ_symm i j]

theorem Shape.scale_eq (g : Shape I J W v) :
    addId (scaled J W v) = fun i j => (v-1)⁻¹*gram J W i j := by
  funext i j
  unfold addId addM scaled deviation
  have := g.large; grind

theorem Shape.scaled_pd (g : Shape I J W v) (h : Loss I J W v L) :
    PD (addId (scaled J W v)) I := by
  rw [g.scale_eq]
  have z : det (gram J W) I ≠ 0 := by
    rw [gram_det g.cols _ _ g.equal]; exact Rat.ne_of_gt (sq_pos h.regular)
  exact (gram_PD z).scale (Rat.inv_pos.mpr (by have := g.large; grind))

theorem Shape.scaled_tr (g : Shape I J W v) : tr I (scaled J W v) = v/(v-1) := by
  rw [tr,total_congr (g := fun _ => (v-1)⁻¹) (by
    intro i hi
    rw [scaled,deviation,g.signs.diag hi,g.size,δ_self]; grind),total_const,g.row_size]
  rfl

theorem Shape.scaled_loss (g : Shape I J W v) (h : Loss I J W v L) :
    LogLE ((1+v/(v-1)) / det (addId (scaled J W v)) I) (L/v) := by
  have a : 0 < v-1 := by have := g.large; grind
  have z : 0 < (v-1)^I.length := Rat.pow_pos a
  have e := h.regular
  rw [g.scale_eq,det,scale_const,power_inverse,show minor (gram J W) I I = _ from gram_det g.cols W I g.equal]
  unfold Loss sizeBound at h
  rwa [show (1+v/(v-1))/(((v-1)^I.length)⁻¹*(minor W I J*minor W I J)) =
      (v-1)^I.length*(1+v/(v-1))/(minor W I J*minor W I J) by grind]

end Barba
end FJ.MaxDet
