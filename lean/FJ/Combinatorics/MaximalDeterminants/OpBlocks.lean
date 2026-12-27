import FJ.Combinatorics.MaximalDeterminants.SupportProduct

/-! Quadratic form bounds under taking submatrices. -/

namespace FJ.MaxDet

variable {α β γ : Type} {I R : List α} {J C : List β} {A : Matrix α β} {b : Rat}

theorem Signs.restrict (h : Signs A I J) (u : R ⊆ I) (v : C ⊆ J) : Signs A R C :=
  fun i hi j hj => h i (u hi) j (v hj)

theorem Signs.energy (h : Signs A I J) : FJ.MaxDet.energy I J A = I.length*(J.length : Rat) := by
  rw [FJ.MaxDet.energy,tr,total_congr (fun _ hi => h.diag hi),total_const]

theorem OpBound.columns (h : OpBound I J A b) (e : C.Nodup) (t : C ⊆ J) :
    OpBound I C A b := by
  intro x
  exact Rat.le_trans (total_subset e t (fun _ _ => sq_nonneg _)) (h x)

theorem OpBound.block (h : OpBound I J A b) (p : 0 ≤ b) (d : R.Nodup) (e : C.Nodup)
    (u : R ⊆ I) (v : C ⊆ J) : OpBound R C A b :=
  (((h.columns e v).transposed p).columns d u).transposed p

theorem OpBound.left_product (h : OpBound I J A b) (p : 0 ≤ b) (K : List γ) (B : Matrix β γ) :
    energy I K (mm J A B) ≤ b*energy J K B := by
  rw [energy_transpose,mm_transpose,energy_transpose J K]
  exact (h.transposed p).product _ _

theorem scaled_op [DecidableEq α] (d : I.Nodup) {n : Rat}
    (p : 0 ≤ b) (a : gramError I J A (fun _ => n) ≤ b*b) : OpBound I J A (n+b) := by
  intro x
  have t := (form_control (A := subM (gram J A) (diag fun _ => n)) p a x).2
  rw [form_sub,form_gram,form_diag d,mul_total] at t
  change gain I J A x - n*dot I x x ≤ b*dot I x x at t
  grind

theorem mm_sub_right (I : List α) (A : Matrix β α) (B C : Matrix α γ) :
    mm I A (subM B C) = subM (mm I A B) (mm I A C) := by
  funext i j
  unfold mm subM
  rw [← total_sub]; exact total_congr fun _ _ => by grind

theorem gram_split {K L : List β} (p : (K++L).Perm J) (A : Matrix α β) :
    gram J A = addM (gram K A) (gram L A) := by
  funext i j; unfold gram mm addM; rw [← total_perm p,total_append]

theorem hollow_gram [DecidableEq α] (J : List β) (X : Matrix α β) :
    hollow (gram J X) = subM (gram J X) (diag fun i => gram J X i i) := by
  funext i j; unfold hollow subM diag δ
  split <;> grind

theorem off_error [DecidableEq α] (I : List α) (J : List β) (X : Matrix α β) (D : α → Rat) :
    energy I I (hollow (gram J X)) ≤ gramError I J X D := by
  have e : hollow (subM (gram J X) (diag D)) = hollow (gram J X) := by
    funext i j; unfold hollow subM diag δ; split <;> grind
  rw [← e]; exact hollow_energy _ _

theorem gram_shift [DecidableEq α] (d : I.Nodup) (J : List β) (X : Matrix α β) (x : α → Rat)
    (g : ∀ i ∈ I, Sign (x i)) :
    form I (hollow (gram J X)) x = gain I J X x - energy I J X := by
  rw [hollow_gram,form_sub,form_gram,form_diag d]
  congr 1
  exact total_congr fun i hi => by rw [(g i hi).square,Rat.mul_one]

end FJ.MaxDet
