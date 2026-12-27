import FJ.Combinatorics.HadamardOrders.Padding
import FJ.Combinatorics.HadamardOrders.Insert

/-! A packet can be made dense in two ways, linked by a fixed
Hadamard matrix. This connection also gives the second Gram. -/
namespace Skew.Band
open Index Poly Numbering Block
set_option linter.unusedSectionVars false

variable {α β : Type} [Index α] [DecidableEq α] [Index β] [DecidableEq β]
  {q t : Int} {r : Nat} {U X Y : Mat α}

theorem right_rotate {A : Fin r → Mat α} (g : Normal A t) (u : Norm U q) :
    Normal (fun j => A j * U) (t*q) := by
  intro φ
  have eq : cross (fun j => A j * U) (fun j => A j * U) φ =
      Uᵀ * cross A A φ * U := by
    simp only [cross,tr_mul,← mul_total,← total_mul,assoc,mul_scale,scale_mul]
  rw [eq,g,mul_scale,mul_one,scale_mul,u.cols,twice,Int.mul_right_comm]

theorem tensor_const {A : Fin r → Mat α} (g : Normal A t) {Z : Mat β} (u : Norm Z q) :
    Normal (fun j => A j ⊗ Z) (t*q) := by
  intro φ
  have eq : cross (fun j => A j ⊗ Z) (fun j => A j ⊗ Z) φ =
      cross A A φ ⊗ (Zᵀ * Z) := by
    simp only [cross,tr_tensor,tensor_mul,← tensor_weight,total_tensor_left]
  rw [eq,g,u.cols,diagonal_tensor,Int.mul_right_comm]

theorem symmetric_lift (V : Mat (Bool × α)) :
    (lift V)ᵀ = lift Vᵀ := by
  have h : littleᵀ = little := Mat.ext (show ∀ i j, littleᵀ i j = little i j by decide +kernel)
  rw [lift,replace_tr,tr_tensor,h];rfl

theorem lift_right (U : Mat α) (V : Mat (Bool × α)) :
    lift V * (U ⊗ 1) = lift (V * (1 ⊗ U)) := by
  have e := congrArg tr (lift_left Uᵀ Vᵀ)
  simpa only [symmetric_lift,tr_mul,tr_tensor,tr_one,tr_tr] using e

theorem exchange_other (V : Mat (Bool × α)) :
    baseF α * lift V = picked V * baseF α := by
  apply Growth.cancel (n:=8) (by decide)
  have f := (baseF_norm (α:=α)).rows
  rw [baseF_symm] at f
  rw [← scale_mul (picked V),← select_one,assoc,f,mul_scale,mul_one]

theorem picked_tr (V : Mat (Bool × α)) :
    (picked V)ᵀ = picked Vᵀ := by
  apply Growth.cancel (n:=8) (by decide)
  rw [← tr_scale,← select_one,← select_one,tr_mul,tr_mul,symmetric_lift,baseF_symm,assoc]

theorem dense_right {V : Mat (Bool × α)} (p : Hits V) (w : Full U) :
    Full (V * (1 ⊗ U)) := by
  rintro ⟨i,x⟩ ⟨j,y⟩
  have v := congrArg (fun M : Mat α => M x y) (site_right V U i j)
  change LocalFrames.Sign ((V * ((1 : Mat Bool) ⊗ U)) (i,x) (j,y))
  change (V * ((1 : Mat Bool) ⊗ U)) (i,x) (j,y) = (atSite V i j * U) x y at v
  obtain ⟨t,h⟩ := p i j x
  rw [v,mul_at,sum_single elems nodup t (mem t)]
  · exact LocalFrames.Sign.prod ((h t).1 rfl) (w _ _)
  · intro l ne; simp [atSite,(h l).2 ne]

theorem dense_left {V : Mat (Bool × α)} (p : Hits Vᵀ) (w : Full U) :
    Full ((1 ⊗ U) * V) := by
  have h := dense_right (U:=Uᵀ) p (fun x y => w y x)
  rw [← tr_one (α:=Bool),← tr_tensor,← tr_mul] at h
  exact fun i j => h j i

theorem turn_unit (U : Mat α) :
    (1 ⊗ F) * (U ⊗ 1) = U ⊗ F := by rw [tensor_mul,one_mul,mul_one]

theorem turn_other (U : Mat α) :
    (U ⊗ 1) * (1 ⊗ F) = U ⊗ F := by rw [tensor_mul,one_mul,mul_one]

def after (U : Mat α) (V : Mat (Bool × α)) := lift (V * (1 ⊗ U))
def before (U : Mat α) (V : Mat (Bool × α)) := picked ((1 ⊗ U) * V)

theorem swap_expand (V : Mat (Bool × α)) (U : Mat α) :
    (U ⊗ F) * after U V = before U V * (U ⊗ F) := by
  rw [after,before,← turn_unit,assoc,lift_left,← assoc (1 ⊗ U),← lift_right,← assoc]
  change baseF α * lift ((1 ⊗ U) * V) * (U ⊗ 1) = _
  rw [exchange_other,assoc]; rfl

theorem after_normal {V : Fin r → Mat (Bool × α)} (p : Plain V) (w : Norm U q) :
    Normal (fun i => after U (V i)) (2*r*q*4) :=
  (tensor_const (right_rotate p.1 (norm_right (α:=Bool) w)) little_norm).change
    expandAt expand_unique

end Skew.Band
