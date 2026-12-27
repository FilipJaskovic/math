import FJ.Combinatorics.MaximalDeterminants.CubicDeterminant

/-! Quadratic forms, the cubic trace and the log determinant of a correlation matrix. -/

namespace FJ.MaxDet

variable {α : Type} {A : Matrix α α} {I : List α} {b : Rat}

theorem form_control (g : 0 ≤ b) (h : energy I I A ≤ b*b) (x : α → Rat) :
    AbsLe (form I A x) (b*dot I x x) := by
  let y := mv I A x
  have v := dot_nonneg I x
  have p := Rat.mul_nonneg g v
  have t : dot I y y ≤ b*b * dot I x x := by
    have q := gain_bound I I (transpose A) x
    rw [← energy_transpose] at q
    exact Rat.le_trans q (Rat.mul_le_mul_of_nonneg_right h v)
  have f := Rat.le_trans (cauchy_dot I y x) (Rat.mul_le_mul_of_nonneg_right t v)
  rw [show b*b*dot I x x*dot I x x = b*dot I x x*(b*dot I x x) by grind] at f
  have u := sq_le f p
  have a := sq_le (a := -dot I y x) (by rwa [show -dot I y x * -dot I y x = dot I y x*dot I y x by grind]) p
  exact ⟨show -(b*dot I x x) ≤ dot I y x by grind,u⟩

theorem cube_lines (s : Symmetric A) (I : List α) :
    trCube I A = total I fun i => form I A (A i) := by
  rw [trCube,triple_entries]
  apply total_congr
  intro i _
  simp only [form,mv,dot,← total_mul]
  apply total_congr
  intro j _
  apply total_congr
  intro k _
  rw [s k i]; grind

theorem cube_scaled (I : List α) (A : Matrix α α) (c : Rat) :
    trCube I (fun i j => c*A i j) = c*c*c*trCube I A := by
  simp only [trCube,triple_entries,← mul_total]
  exact total_congr fun _ _ => total_congr fun _ _ => total_congr fun _ _ => by grind

theorem cube_control (s : Symmetric A) (g : 0 ≤ b) (h : energy I I A ≤ b*b) :
    AbsLe (trCube I A) (b*energy I I A) := by
  rw [cube_lines s,energy,tr,← mul_total]
  exact AbsLe.total fun i _ => form_control g h (A i)

variable [DecidableEq α]

theorem subId_addId (A : Matrix α α) : addId (subM A δ) = A := by
  funext i j; unfold subM addId addM; grind

theorem Symmetric.subId (s : Symmetric A) : Symmetric (subM A δ) := s.sub δ_symm

omit [DecidableEq α] in
theorem unit_trace (h : ∀ i ∈ I, A i i = 1) : tr I A = I.length := by
  rw [tr,total_congr h,total_const,Rat.mul_one]

theorem trace_subId (h : ∀ i ∈ I, A i i = 1) : tr I (subM A δ) = 0 := by
  rw [tr_sub,unit_trace h,unit_trace (fun i _ => δ_self i)]; grind

omit [DecidableEq α] in
theorem PD.log_loss (d : PD A I) (h : ∀ i ∈ I, A i i = 1) :
    LogLE (det A I) (-(pivotLoss I A)) := by
  have p := LogLE.prod_le (f := id) (L := pivots A I)
    (g := fun x => x-1) (fun _ hx => LogLE.tangent (d.pivots_pos _ hx))
  rw [d.pivot_product] at p
  rw [pivotLoss,unit_trace h]
  exact p.weaken (by unfold upperSum; grind)

theorem PD.cubic_unit (p : PD A I) (s : Symmetric A) (d : I.Nodup) (h : ∀ i ∈ I, A i i = 1) :
    LogLE (det A I) (-(energy I I (subM A δ))/2+trCube I (subM A δ)/3) := by
  have f := cubic_det s.subId d (by rwa [subId_addId])
  rw [subId_addId,cubicTrace,trace_subId h] at f
  exact f.weaken (by grind)

theorem PD.error_loss (p : PD A I) (s : Symmetric A) (d : I.Nodup) (h : ∀ i ∈ I, A i i = 1)
    {c : Rat} (v : 0 < c) : energy I I (subM A δ) ≤ potential c (pivotLoss I A) := by
  have eq : energy I I (subM A δ) = energy I I (hollow A) := by
    apply energy_congr
    intro i hi j _
    by_cases ne : i = j
    · subst j; simp [hollow,subM,h i hi]; grind
    simp [hollow,subM,δ,ne]; grind
  rw [eq]
  exact p.hollow_bound s d (fun i hi => by rw [h i hi]; exact Rat.le_refl) v

end FJ.MaxDet
