import FJ.Combinatorics.MaximalDeterminants.Extremal

/-! Rectangular trace identities and a rational form of the rank bound. -/

namespace FJ.MaxDet

variable {α β γ : Type}

def tr (I : List α) (A : Matrix α α) := total I (fun i => A i i)
def energy (I : List α) (J : List β) (A : Matrix α β) := tr I (gram J A)
def subM (A B : Matrix α β) : Matrix α β := fun i j => A i j - B i j
def gramError [DecidableEq α] (I : List α) (J : List β) (A : Matrix α β) (d : α → Rat) :=
  energy I I (subM (gram J A) (diag d))

theorem total_transpose (I : List α) (J : List β) (A : Matrix α β) :
    total I (fun i => total J (A i)) = total J (fun j => total I (transpose A j)) := total_comm I J A

theorem tr_mm (I : List α) (J : List β) (A : Matrix α β) (B : Matrix β α) :
    tr I (mm J A B) = tr J (mm I B A) := by
  unfold tr mm
  rw [total_comm I J (fun i j => A i j * B j i)]
  apply total_congr
  intro j _
  apply total_congr
  intro i _
  exact Rat.mul_comm _ _

theorem energy_sum (I : List α) (J : List β) (A : Matrix α β) :
    energy I J A = total I (fun i => total J (fun j => A i j * A i j)) := rfl

theorem energy_transpose (I : List α) (J : List β) (A : Matrix α β) :
    energy I J A = energy J I (transpose A) := tr_mm I J A (transpose A)

theorem energy_nonneg (I : List α) (J : List β) (A : Matrix α β) : 0 ≤ energy I J A :=
  total_nonneg fun _ _ => dot_nonneg _ _

theorem energy_gram (I : List α) (J : List β) (A : Matrix α β) :
    energy I I (gram J A) = energy J J (gram I (transpose A)) := by
  have t : transpose (gram J A) = gram J A := funext fun _ => funext fun _ => gram_symm _ _ _ _
  have u : transpose (gram I (transpose A)) = gram I (transpose A) :=
    funext fun _ => funext fun _ => gram_symm _ _ _ _
  change tr I (mm I (gram J A) (transpose (gram J A))) =
    tr J (mm J (gram I (transpose A)) (transpose (gram I (transpose A))))
  rw [t,u]
  unfold gram
  rw [mm_assoc J I,tr_mm I J A,mm_assoc]
  simp only [mm_assoc]; rfl

theorem cauchy_sum (I : List α) (x : α → Rat) :
    total I x * total I x ≤ I.length * total I (fun i => x i*x i) := by
  have p := total_nonneg (l := I) (f := fun i => total I (fun j => (x i - x j)*(x i - x j)))
    (fun _ _ => total_nonneg fun _ _ => sq_nonneg _)
  have f (i j : α) : (x i-x j)*(x i-x j) = x i*x i + x j*x j - 2*(x i*x j) := by grind
  simp only [f,total_sub,total_add,total_const,mul_total,total_mul] at p

  grind

theorem cauchy_dot (I : List α) (x y : α → Rat) :
    dot I x y * dot I x y ≤ dot I x x * dot I y y := by
  have z := total_nonneg (l := I) (f := fun i =>
    total I (fun j => (x i*y j-y i*x j)*(x i*y j-y i*x j)))
    (fun _ _ => total_nonneg fun _ _ => sq_nonneg _)
  have f (i j : α) : (x i*y j-y i*x j)*(x i*y j-y i*x j) =
      (x i*x i)*(y j*y j)+(y i*y i)*(x j*x j)-2*((x i*y i)*(x j*y j)) := by grind
  simp only [f,total_sub,total_add,mul_total,total_mul] at z
  unfold dot
  rw [Rat.mul_comm (total I fun i => y i*y i) (total I fun i => x i*x i)] at z
  grind

theorem trace_bound (I : List α) (A : Matrix α α) :
    tr I A * tr I A ≤ I.length * energy I I A := by
  refine Rat.le_trans (cauchy_sum I (fun i => A i i)) ?_
  apply Rat.mul_le_mul_of_nonneg_left _ Rat.natCast_nonneg
  apply total_mono
  intro i hi
  exact term_le_total (l := I) (f := fun j => A i j * A i j) (fun _ _ => sq_nonneg _) hi

theorem trace_square_cycle (I : List α) (J : List β) (A : Matrix α β) (B : Matrix β α) :
    tr I (mm I (mm J A B) (mm J A B)) = tr J (mm J (mm I B A) (mm I B A)) := by
  rw [mm_assoc J I,tr_mm I J A]
  simp only [mm_assoc]

def weightedColumn (I : List α) (w : α → Rat) (A : Matrix α β) :=
  mm I (transpose A) (fun i j => w i * A i j)

theorem weightedColumn_symm (I : List α) (w : α → Rat) (A : Matrix α β) :
    transpose (weightedColumn I w A) = weightedColumn I w A := by
  funext i j
  apply total_congr
  intro k _
  simp only [transpose]; grind

theorem weighted_row (J : List β) (w : α → Rat) (A : Matrix α β) :
    mm J (fun i j => w i * A i j) (transpose A) = fun i j => w i * gram J A i j := by
  funext i j
  simp only [mm,gram,Rat.mul_assoc,mul_total]

theorem weighted_trace (I : List α) (J : List β) (w : α → Rat) (A : Matrix α β) :
    tr J (weightedColumn I w A) = total I (fun i => w i * gram J A i i) := by
  unfold weightedColumn
  rw [tr_mm,weighted_row]; rfl

theorem weighted_energy (I : List α) (J : List β) (w : α → Rat) (A : Matrix α β) :
    energy J J (weightedColumn I w A) =
      total I (fun i => total I (fun j => w i*w j*(gram J A i j*gram J A i j))) := by
  rw [energy,gram,weightedColumn_symm]
  unfold weightedColumn
  rw [trace_square_cycle,weighted_row]
  apply total_congr
  intro i _
  apply total_congr
  intro j _
  simp only [gram_symm J A j i]; grind

theorem squared_gram_trace (I : List α) (J : List β) (A : Matrix α β) :
    energy I J A * energy I J A ≤ J.length * energy I I (gram J A) := by
  have t := trace_bound J (gram I (transpose A))
  rw [energy_transpose I J A,energy_gram]
  exact t

theorem energy_scaled (I : List α) (J : List β) (A : Matrix α β) (c : Rat) :
    energy I J (fun i j => c * A i j) = c*c*energy I J A := by
  simp only [energy_sum,← mul_total]
  apply total_congr
  intro i _
  apply total_congr
  intro j _
  grind

end FJ.MaxDet
