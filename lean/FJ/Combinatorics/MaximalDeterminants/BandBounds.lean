import FJ.Combinatorics.MaximalDeterminants.CubicNorm
import FJ.Combinatorics.MaximalDeterminants.Deficit

/-! Entering the leading band from either a determinant or a squared Gram error. -/

namespace FJ.MaxDet.Band

variable {n x : Rat}

def cutoff (n : Rat) := 8*n⁻¹+32*n⁻¹*n⁻¹

theorem inverse_small (p : 1024 ≤ n) : 0 < n⁻¹ ∧ n⁻¹ ≤ 1/1024 := by
  have t : 0 < n := by grind
  refine ⟨Rat.inv_pos.mpr t,Rat.le_of_mul_le_mul_right ?_ t⟩
  rw [Rat.inv_mul_cancel _ (Rat.ne_of_gt t)]
  grind

theorem cutoff_bound (p : 1024 ≤ n) :
    cutoff n ≤ (257/32)*n⁻¹ ∧ cutoff n ≤ (257/32768) := by
  obtain ⟨u,v⟩ := inverse_small p
  have t := Rat.mul_le_mul_of_nonneg_right v (Rat.le_of_lt u)
  unfold cutoff; grind

theorem linear_step (t : 0 < x) (q : x ≤ 1/1024) :
    LogLE ((1-4*x)⁻¹) (4*x+16*x*x) := by
  let y := 4*x/(1-4*x)
  have p : 0 < 1-4*x := by grind
  have g : 0 < y := div_pos (by grind) p
  have v : y ≤ 1/2 := (div_le p).mpr (by grind)
  have e : y*(1-4*x) = 4*x := Rat.div_mul_cancel (Rat.ne_of_gt p)
  have s := Rat.mul_pos g t
  have w : 4*x ≤ y := by grind
  have r := Rat.mul_le_mul_of_nonneg_left v (sq_nonneg y)
  have a : cubic y ≤ y-y*y/3 := by unfold cubic; grind
  have c := Rat.mul_le_mul_of_nonneg_left q (sq_nonneg x)
  have f : y-y*y/3 ≤ 4*x+16*x*x := by
    apply Rat.le_of_mul_le_mul_right _ p
    rw [show (y-y*y/3)*(1-4*x) = y*(1-4*x)-y*y/3*(1-4*x) by grind,e,show y*y/3*(1-4*x) = 4*y*x/3 by
      rw [show y*y/3*(1-4*x) = y*(y*(1-4*x))/3 by grind,e]; grind]
    have := Rat.mul_le_mul_of_nonneg_right w (Rat.le_of_lt t)
    grind
  rw [show (1-4*x)⁻¹ = 1+y by unfold y; grind]
  exact (LogLE.cubic_bound (by grind)).weaken (Rat.le_trans a f)

theorem log_from_linear (p : 1024 ≤ n)
    (h : (1-4/n)*(1-4/n) ≤ x) : LogLE x⁻¹ (cutoff n) := by
  obtain ⟨a,b⟩ := inverse_small p
  have u := linear_step a b
  rw [Rat.div_def] at h
  have d : 0 < (1-4*n⁻¹)*(1-4*n⁻¹) := sq_pos (by grind)
  have g : 0 < x := by grind
  have f : x⁻¹ ≤ ((1-4*n⁻¹)*(1-4*n⁻¹))⁻¹ := by
    apply Rat.le_of_mul_le_mul_right _ d
    rw [Rat.inv_mul_cancel _ (Rat.ne_of_gt d)]
    have t := Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt (Rat.inv_pos.mpr g))
    rwa [Rat.inv_mul_cancel _ (Rat.ne_of_gt g)] at t
  rw [Rat.inv_mul_rev] at f
  exact ((u.mul u).of_le (Rat.inv_pos.mpr g) f).weaken (by unfold cutoff; grind)

theorem coarse_bound {r E : Rat} (p : 1024 ≤ n) (lo : 0 ≤ r) (hi : r ≤ cutoff n)
    (g : E ≤ potential (1/16) r) : E ≤ (2/15)*(2/15) := by
  have t := (cutoff_bound p).2
  have u := Rat.le_trans hi t
  have w := mul_mono lo lo u u
  unfold potential at g
  grind

theorem refined_bound {E t : Rat} (p : 1024 ≤ n)
    (g : t ≤ 2/15*E) (u : E/2-t/3 ≤ cutoff n) : E*(n*n) ≤ 18*n := by
  have v := (cutoff_bound p).1
  have a := (inverse_small p).1
  have w : E ≤ 18*n⁻¹ := by grind
  have z : 0 < n := by grind
  have f := Rat.mul_le_mul_of_nonneg_right w (sq_nonneg n)
  rwa [show 18*n⁻¹*(n*n) = 18*n by grind] at f

variable {α : Type} [DecidableEq α] {I : List α} {G : Matrix α α}

theorem log_to_energy (g : PD G I) (s : Symmetric G) (d : I.Nodup)
    (e : ∀ i ∈ I, G i i = 1) (p : 1024 ≤ n) (t : LogLE (det G I)⁻¹ (cutoff n)) :
    energy I I (subM G δ) ≤ (2/15)*(2/15) ∧ energy I I (subM G δ)*(n*n) ≤ 18*n := by
  have b := (g.log_loss e).compare t
  have l := coarse_bound p (g.loss_nonneg s) (by grind) (g.error_loss s d e (by grind))
  have a := (g.cubic_unit s d e).compare t
  exact ⟨l,refined_bound p (cube_control s.subId (by grind) l).2 (by grind)⟩

end FJ.MaxDet.Band
