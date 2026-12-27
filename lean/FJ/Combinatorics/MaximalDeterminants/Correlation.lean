import FJ.Combinatorics.MaximalDeterminants.NearIdentity

/-! A global stability estimate for correlation matrices. It applies without
assuming small Frobenius error at the outset. -/

namespace FJ.MaxDet

variable {α : Type} [DecidableEq α]

def hollow (A : Matrix α α) : Matrix α α := fun i j => if i = j then 0 else A i j

theorem hollow_energy (I : List α) (A : Matrix α α) :
    energy I I (hollow A) ≤ energy I I A := by
  apply total_mono
  intro i _
  apply total_mono
  intro j _
  simp only [transpose,hollow]; split
  · rw [Rat.mul_zero]; exact sq_nonneg _
  · exact Rat.le_refl

theorem hollow_cons {I : List α} {i : α} (d : i ∉ I) {A : Matrix α α} (h : Symmetric A) :
    energy (i::I) (i::I) (hollow A) = 2*dot I (A i) (A i) + energy I I (hollow A) := by
  have t : ∀ j ∈ I, hollow A i j = A i j := fun j hj => if_neg (by grind)
  have s : ∀ j ∈ I, transpose (hollow A) i j = A i j := by
    intro j hj; rw [transpose,hollow,if_neg (show j ≠ i by grind),h j i]
  rw [energy_cons,dot_congr t t,dot_congr s s,show hollow A i i = 0 from if_pos rfl]
  grind

omit [DecidableEq α] in
theorem schur_decomp {A : Matrix α α} (h : Symmetric A) (i : α) :
    A = addM (schur A i i) (spike (A i) (A i) (A i i)) := by
  funext j k
  unfold addM schur spike
  rw [h j i]; grind

theorem hollow_add (A B : Matrix α α) : hollow (addM A B) = addM (hollow A) (hollow B) := by
  funext i j; simp only [hollow,addM]; split <;> grind

def pivotLoss (I : List α) (A : Matrix α α) := tr I A - I.length - upperSum I A

omit [DecidableEq α] in
theorem loss_cons {A : Matrix α α} (h : Symmetric A) (i : α) (I : List α) :
    pivotLoss (i::I) A = pivotLoss I (schur A i i) + (A i i)⁻¹*dot I (A i) (A i) := by
  have v : tr I A = tr I (schur A i i) + (A i i)⁻¹*dot I (A i) (A i) := by
    calc
      tr I A = tr I (addM (schur A i i) (spike (A i) (A i) (A i i))) :=
        congrArg (tr I) (schur_decomp h i)
      _ = _ := by rw [← spike_trace]; exact total_add _ _ _
  rw [pivotLoss,pivotLoss,show tr (i::I) A = A i i + tr I A from rfl,v,
    List.length_cons,Rat.natCast_add]
  simp only [upperSum,pivots,total_cons]
  grind

omit [DecidableEq α] in
theorem PD.loss_nonneg {A : Matrix α α} {I : List α} (d : PD A I) (h : Symmetric A) :
    0 ≤ pivotLoss I A := by
  induction I generalizing A with
  | nil => simp [pivotLoss,upperSum,pivots,tr]; grind
  | cons i I ih =>
    rw [pd_cons] at d
    rw [loss_cons h]
    have := ih d.2 (h.schur i)
    have t := Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr d.1)) (dot_nonneg I (A i))
    grind

def potential (c x : Rat) := 2*(1+c)*x+(1+c⁻¹)*(x*x)

theorem potential_square {c : Rat} (p : 0 < c) (x : Rat) :
    potential c x ≤ (c+(1+c⁻¹)*x)*(c+(1+c⁻¹)*x) := by
  have a := Rat.inv_pos.mpr p
  have e := Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt a) (show 0 ≤ 1+c⁻¹ by grind))
    (sq_nonneg x)
  have r := sq_nonneg c
  rw [show (c+(1+c⁻¹)*x)*(c+(1+c⁻¹)*x) = potential c x + c*c + c⁻¹*(1+c⁻¹)*(x*x)
    by unfold potential; grind]
  grind

theorem potential_succ {c : Rat} (p : 0 < c) (x t : Rat) :
    2*t + (potential c x + 2*((c+(1+c⁻¹)*x)*t) + t*t) ≤ potential c (x+t) := by
  have := Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr p)) (sq_nonneg t)
  rw [show potential c (x+t) = 2*t + (potential c x + 2*((c+(1+c⁻¹)*x)*t) + t*t) +
      c⁻¹*(t*t) by unfold potential; grind]
  grind

theorem PD.hollow_bound {A : Matrix α α} {I : List α} (d : PD A I) (h : Symmetric A)
    (e : I.Nodup) (u : ∀ i ∈ I, A i i ≤ 1) {c : Rat} (p : 0 < c) :
    energy I I (hollow A) ≤ potential c (pivotLoss I A) := by
  induction I generalizing A with
  | nil =>
    simp [potential,energy,pivotLoss,tr,upperSum,pivots]
    grind
  | cons i I ih =>
    obtain ⟨hi,en⟩ := List.nodup_cons.mp e
    obtain ⟨pos,s⟩ := (pd_cons _ _ _).mp d
    let B := schur A i i
    let C := spike (A i) (A i) (A i i)
    let x := pivotLoss I B
    let t := (A i i)⁻¹ * dot I (A i) (A i)
    have t0 : 0 ≤ t := Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr pos)) (dot_nonneg _ _)
    have y : dot I (A i) (A i) ≤ t := by
      have z := Rat.mul_le_mul_of_nonneg_right (u i (by simp)) t0
      rw [Rat.one_mul,show A i i * t = dot I (A i) (A i) by unfold t; grind] at z
      exact z
    have r : energy I I (hollow B) ≤ potential c x :=
      ih s (h.schur i) en (fun j hj => Rat.le_trans (schur_decrease A h i pos j)
        (u j (by simp [hj])))
    have p0 := Rat.inv_pos.mpr p
    have x0 : 0 ≤ x := s.loss_nonneg (h.schur i)
    have z := Rat.mul_nonneg (show 0 ≤ 1+c⁻¹ by grind) x0
    have a : energy I I (hollow C) ≤ t*t := by
      refine Rat.le_trans (hollow_energy I C) ?_
      unfold C t; rw [spike_energy]; grind
    have b := (energy_triangle (show 0 ≤ c+(1+c⁻¹)*x by grind) t0
      (Rat.le_trans r (potential_square p x)) a).1
    have eq : energy I I (hollow A) = energy I I (addM (hollow B) (hollow C)) :=
      congrArg (energy I I) (congrArg hollow (schur_decomp h i) |>.trans (hollow_add B C))
    rw [hollow_cons hi h,eq,loss_cons h]
    change 2*dot I (A i) (A i) + energy I I (addM (hollow B) (hollow C)) ≤ potential c (x+t)
    refine Rat.le_trans ?_ (potential_succ p x t)
    grind

theorem correlation_stability {A : Matrix α α} {I : List α} (d : PD A I)
    (h : Symmetric A) (e : I.Nodup) (u : ∀ i ∈ I, A i i = 1) {c : Rat} (p : 0 < c) :
    energy I I (subM A δ) ≤ potential c ((det A I)⁻¹-1) := by
  have eq : energy I I (subM A δ) = energy I I (hollow A) := by
    apply energy_congr
    intro i hi j _
    by_cases ne : i = j
    · subst j; simp [hollow,subM,u i hi]; grind
    · simp [hollow,subM,ne,δ_zero]; grind
  have t : tr I A = I.length := by rw [tr,total_congr u,total_const,Rat.mul_one]
  have z := d.loss_nonneg h
  have k := d.tangent.2
  have r : pivotLoss I A ≤ (det A I)⁻¹-1 := by rw [pivotLoss,t]; grind
  rw [eq]
  refine Rat.le_trans (d.hollow_bound h e (fun i hi => by rw [u i hi]; exact Rat.le_refl) p) ?_
  have a := Rat.mul_le_mul_of_nonneg_left r (show 0 ≤ 2*(1+c) by grind)
  have b := Rat.mul_le_mul_of_nonneg_left (mul_mono z z r r)
    (show 0 ≤ 1+c⁻¹ by have := Rat.inv_pos.mpr p; grind)
  unfold potential; grind

end FJ.MaxDet
