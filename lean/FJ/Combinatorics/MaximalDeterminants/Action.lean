import FJ.Combinatorics.MaximalDeterminants.Frames

/-! Quadratic forms, operator bounds and the Frobenius norm. -/

namespace FJ.MaxDet

variable {α β γ : Type} {I : List α} {J : List β} {A : Matrix α β}

def mv (J : List β) (A : Matrix α β) (x : β → Rat) : α → Rat := fun i => dot J (A i) x
def form (I : List α) (A : Matrix α α) (x : α → Rat) := dot I (mv I A x) x
def gain (I : List α) (J : List β) (A : Matrix α β) (x : α → Rat) :=
  dot J (mv I (transpose A) x) (mv I (transpose A) x)
def OpBound (I : List α) (J : List β) (A : Matrix α β) (b : Rat) :=
  ∀ x : α → Rat, gain I J A x ≤ b * dot I x x

theorem mv_mm (J : List β) (K : List γ) (A : Matrix α β) (B : Matrix β γ) (x : γ → Rat) :
    mv K (mm J A B) x = mv J A (mv K B x) := by
  funext i
  simp only [mv,mm,dot,← total_mul,← mul_total,Rat.mul_assoc]
  exact total_comm K J _

theorem mv_congr {B : Matrix α β} {x y : β → Rat} {i : α}
    (c : ∀ j ∈ J, A i j = B i j) (e : ∀ j ∈ J, x j = y j) :
    mv J A x i = mv J B y i := dot_congr c e

theorem mv_adjoint (I : List α) (J : List β) (A : Matrix α β) (x : β → Rat) (y : α → Rat) :
    dot I (mv J A x) y = dot J (mv I (transpose A) y) x := by
  simp only [dot,mv,transpose,← total_mul]
  rw [total_comm I J (fun i j => A i j*x j*y i)]
  apply total_congr
  intro _ _
  apply total_congr
  intro _ _
  grind

theorem mv_add (I : List α) (A B : Matrix β α) (x : α → Rat) :
    mv I (fun i j => A i j + B i j) x = fun i => mv I A x i + mv I B x i := by
  funext i; exact dot_add I (A i) (B i) x

theorem mv_sub (I : List α) (A B : Matrix β α) (x : α → Rat) :
    mv I (subM A B) x = fun i => mv I A x i - mv I B x i := by
  funext i; exact dot_sub I (A i) (B i) x

theorem mv_smul (I : List α) (A : Matrix β α) (c : Rat) (x : α → Rat) :
    mv I (fun i j => c*A i j) x = fun i => c * mv I A x i := by
  funext i; exact dot_smul I (A i) x c

theorem mv_diag [DecidableEq α] (d : I.Nodup) (a x : α → Rat) {i : α} (hi : i ∈ I) :
    mv I (diag a) x i = a i * x i := by
  unfold mv dot diag
  rw [total_congr (g := fun j => δ i j * (a i * x j)) (fun j _ => by
    by_cases ne : i = j
    · subst j; grind
    · rw [δ_zero ne]; grind),total_δ d hi (fun j => a i*x j)]

theorem form_gram (I : List α) (J : List β) (A : Matrix α β) (x : α → Rat) :
    form I (gram J A) x = gain I J A x := by
  rw [form,gram,mv_mm,mv_adjoint]; rfl

theorem form_sub (I : List α) (A B : Matrix α α) (x : α → Rat) :
    form I (subM A B) x = form I A x - form I B x := by
  rw [form,mv_sub,dot_sub]; rfl

theorem form_diag [DecidableEq α] (d : I.Nodup) (a x : α → Rat) :
    form I (diag a) x = total I (fun i => a i * (x i*x i)) := by
  apply total_congr
  intro i hi
  rw [mv_diag d a x hi,Rat.mul_assoc]

theorem Orthogonal.gain [DecidableEq α] {a : Rat} (h : Orthogonal I J A a)
    (d : I.Nodup) (x : α → Rat) : FJ.MaxDet.gain I J A x = a * dot I x x := by
  rw [← form_gram,form]
  have z (i : α) (hi : i ∈ I) : mv I (gram J A) x i = a*x i := by
    rw [mv_congr (B := fun i j => a * δ i j) (h i hi) (fun _ _ => rfl),mv_smul]
    exact congrArg (a * ·) (total_δ d hi x)
  rw [dot_congr z (fun _ _ => rfl),dot_smul]

theorem gain_nonneg (I : List α) (J : List β) (A : Matrix α β) (x : α → Rat) :
    0 ≤ gain I J A x := dot_nonneg _ _

theorem gain_bound (I : List α) (J : List β) (A : Matrix α β) (x : α → Rat) :
    gain I J A x ≤ energy I J A * dot I x x := by
  rw [energy_transpose,energy,tr,← total_mul]
  exact total_mono fun j _ => cauchy_dot I (transpose A j) x

theorem OpBound.transposed {b : Rat} (bp : 0 ≤ b) (h : OpBound I J A b) : OpBound J I (transpose A) b := by
  intro y
  let z := mv J A y
  change dot I z z ≤ b*dot J y y
  have t := cauchy_dot J (mv I (transpose A) z) y
  rw [← mv_adjoint] at t
  have s := Rat.le_trans t (Rat.mul_le_mul_of_nonneg_right (h z) (dot_nonneg J y))
  change dot I z z * dot I z z ≤ b*dot I z z*dot J y y at s
  by_cases p : dot I z z = 0
  · rw [p]; exact Rat.mul_nonneg bp (dot_nonneg J y)
  exact Rat.le_of_mul_le_mul_left (by rw [show dot I z z * (b*dot J y y) = b*dot I z z*dot J y y by grind]; exact s)
    (by have := dot_nonneg I z; grind)

theorem OpBound.product {b : Rat} (h : OpBound I J A b) (K : List γ) (B : Matrix γ α) :
    energy K J (mm I B A) ≤ b * energy K I B := by
  rw [energy,tr,energy,tr,← mul_total]
  apply total_mono
  intro k _
  have f : mm I B A k = mv I (transpose A) (B k) := by
    funext j; exact dot_comm I (B k) (transpose A j)
  rw [gram_at,f]
  exact h (B k)

theorem OpBound.gram {b : Rat} (h : OpBound I J A b) :
    energy J J (FJ.MaxDet.gram I (transpose A)) ≤ b * energy I J A := by
  rw [energy_transpose I J A]
  exact h.product J (transpose A)

theorem Frame.matrix_bessel {F : List (α → Rat)} (d : Frame I F)
    (J : List β) (A : Matrix α β) :
    total F (fun y => gain I J A y / dot I y y) ≤ energy I J A := by
  rw [energy_transpose,energy,tr]
  have t := total_mono (l := J) (fun j _ => d.bessel (transpose A j))
  rw [total_comm J F (fun j y => shadow I (transpose A j) y)] at t
  refine Rat.le_trans ?_ t
  apply total_mono
  intro y _
  simp only [shadow,gain,dot,mv,Rat.div_def,total_mul]
  exact Rat.le_refl

end FJ.MaxDet
