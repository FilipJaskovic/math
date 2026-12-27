import FJ.Combinatorics.MaximalDeterminants.PositiveForm

/-! Variational lower bounds on a trace of an inverse, expressed only in
terms of quadratic forms. The columns of the trial matrix are stored as rows. -/

namespace FJ.MaxDet

variable {α β : Type} {I : List α} {J : List β} {A B : Matrix α α} {F : Matrix β α}
  {i : α} {t u : Rat}

def CompressionBound (I : List α) (J : List β) (A B : Matrix α α) (F : Matrix β α) (t u : Rat) :=
  ∀ x, form I B x + u*total J (fun j => dot I (F j) x * dot I (F j) x) ≤ t*form I A x

def trial (I : List α) (J : List β) (A : Matrix α α) (F Y : Matrix β α) :=
  total J fun j => 2*dot I (F j) (Y j) - form I A (Y j)

def pivotResidual (A : Matrix α α) (i : α) (F : Matrix β α) : Matrix β α :=
  fun j k => F j k-F j i*A i k/A i i

theorem pivotResidual_dot (A : Matrix α α) (i : α) (F : Matrix β α)
    (I : List α) (x : α → Rat) (j : β) :
    dot I (pivotResidual A i F j) x = dot I (F j) x - F j i*dot I (A i) x/A i i := by
  simp only [dot,← mul_total,Rat.div_def,← total_mul,← total_sub]
  exact total_congr fun _ _ => by unfold pivotResidual; grind

theorem trial_step (p : 0 < A i i) (s : Symmetric A) (I : List α) (J : List β)
    (F Y : Matrix β α) :
    trial (i::I) J A F Y ≤
      total J (fun j => F j i*F j i)/A i i + trial I J (schur A i i) (pivotResidual A i F) Y := by
  unfold trial
  rw [Rat.div_def,← total_mul,← total_add]
  apply total_mono
  intro j _
  rw [form_complete s p,pivotResidual_dot,show dot (i::I) (F j) (Y j) =
    F j i*Y j i+dot I (F j) (Y j) from rfl]
  let r := Y j i + dot I (A i) (Y j)/A i i
  have t := Rat.mul_nonneg (Rat.le_of_lt p) (sq_nonneg (r-F j i/A i i))
  have v : A i i*((r-F j i/A i i)*(r-F j i/A i i)) =
      A i i*r*r-2*r*F j i+F j i*F j i*(A i i)⁻¹ := by grind
  rw [v] at t; unfold r at t; grind

variable [DecidableEq α]

theorem form_unit (d : I.Nodup) (hi : i ∈ I) (A : Matrix α α) :
    form I A (δ i) = A i i := by
  rw [form,dot_comm,dot,total_δ d hi,mv,dot_comm,dot,total_δ d hi]

theorem CompressionBound.pivot (h : CompressionBound I J A B F t u)
    (d : I.Nodup) (hi : i ∈ I) :
    B i i + u*total J (fun j => F j i*F j i) ≤ t*A i i := by
  have e := h (δ i)
  have f (j : β) : dot I (F j) (δ i) = F j i := by rw [dot_comm,dot,total_δ d hi]
  simp only [form_unit d hi,f] at e; exact e

theorem CompressionBound.drop (h : CompressionBound (i::I) J A B F t u)
    (d : i ∉ I) (s : Symmetric A) (v : Symmetric B) (p : 0 < A i i) (q : 0 < B i i) :
    CompressionBound I J (schur A i i) (schur B i i) (pivotResidual A i F) t u := by
  intro x
  let y := minimizeAt A I i x
  have z (j : β) : dot (i::I) (F j) y = dot I (pivotResidual A i F j) x := by
    change F j i*y i+dot I (F j) y = _
    rw [pivotResidual_dot,dot_congr (fun _ _ => rfl) (minimize_rest d A x)]
    unfold y; rw [minimizeAt,if_pos rfl]; grind
  have e := h y
  rw [minimized d s p,form_complete v q,form_congr (minimize_rest d A x)] at e
  simp only [z] at e
  have := Rat.mul_nonneg (Rat.le_of_lt q) (sq_nonneg (y i+dot I (B i) y/B i i))
  grind

end FJ.MaxDet
