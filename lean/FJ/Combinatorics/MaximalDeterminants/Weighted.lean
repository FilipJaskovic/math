import FJ.Combinatorics.MaximalDeterminants.Positive

/-!
Weight a kernel C by a positive diagonal w. The quantity to maximize is
det(I + diag(w) C), but diag(1/w) + C is symmetric and has the same
positive-pivot tests. Eliminating a prefix does not use any of the weights
on its complement.
-/

namespace FJ.MaxDet

variable {α : Type}

def step (w : α → Rat) (C : Matrix α α) (i : α) : Matrix α α :=
  fun k l => C k l - C k i / ((w i)⁻¹ + C i i) * C i l

def sweep (w : α → Rat) (C : Matrix α α) : List α → Matrix α α
  | [] => C
  | i :: I => sweep w (step w C i) I

theorem Symmetric.step {C : Matrix α α} (s : Symmetric C) (w : α → Rat) (i : α) :
    Symmetric (step w C i) := by
  intro j k
  unfold FJ.MaxDet.step
  rw [s j k,s j i,s k i,Rat.div_def,Rat.div_def]
  grind

theorem Symmetric.sweep {C : Matrix α α} (s : Symmetric C) (w : α → Rat) (I : List α) :
    Symmetric (sweep w C I) := by
  induction I generalizing C with
  | nil => exact s
  | cons i I ih => exact ih (s.step w i)

theorem sweep_congr {w z : α → Rat} {I : List α} (h : ∀ i ∈ I, w i = z i)
    (C : Matrix α α) : sweep w C I = sweep z C I := by
  induction I generalizing C with
  | nil => rfl
  | cons i I ih =>
    have e : step w C i = step z C i := by
      funext a b; simp only [step,h i (by simp)]
    rw [sweep,sweep,e]
    exact ih (fun j hj => h j (by simp [hj])) _

variable [DecidableEq α]

def shifted (w : α → Rat) (C : Matrix α α) : Matrix α α :=
  fun i j => δ i j * (w i)⁻¹ + C i j

def weighted (w : α → Rat) (C : Matrix α α) (I : List α) :=
  prod I w * det (shifted w C) I

@[simp] theorem shifted_self (w : α → Rat) (C : Matrix α α) (i : α) :
    shifted w C i i = (w i)⁻¹ + C i i := by simp [shifted]

theorem Symmetric.shifted {C : Matrix α α} (s : Symmetric C) (w : α → Rat) :
    Symmetric (shifted w C) := by
  intro i j
  by_cases e : i = j
  · rw [e]
  simp [FJ.MaxDet.shifted,δ_zero e,δ_zero (Ne.symm e),Rat.zero_add,s i j]

theorem weighted_eq {I : List α} {w : α → Rat} (h : ∀ i ∈ I, 0 < w i) (C : Matrix α α) :
    weighted w C I = det (fun i j => δ i j + w i * C i j) I := by
  unfold weighted det
  rw [← scale_rows]
  apply minor_congr
  intro i hi j _
  unfold shifted
  have t := Rat.mul_inv_cancel _ (Rat.ne_of_gt (h i hi))
  grind

theorem weighted_congr {I : List α} {w z : α → Rat} (h : ∀ i ∈ I, w i = z i)
    (C : Matrix α α) : weighted w C I = weighted z C I := by
  unfold weighted det
  rw [prod_congr h]
  congr 1
  exact minor_congr fun i hi j _ => by simp only [shifted,h i hi]

theorem shifted_congr {I : List α} {w z : α → Rat} (h : ∀ i ∈ I, w i = z i)
    {C : Matrix α α} (p : PD (shifted w C) I) : PD (shifted z C) I :=
  p.congr fun i hi j _ => by simp only [shifted,h i hi]

theorem weighted_perm {I K : List α} (p : I.Perm K) (w : α → Rat) (C : Matrix α α) :
    weighted w C I = weighted w C K := by
  unfold weighted
  rw [prod_perm p,simultaneous_perm p]

theorem weighted_pos {I : List α} {w : α → Rat} {C : Matrix α α}
    (h : ∀ i ∈ I, 0 < w i) (p : PD (shifted w C) I) : 0 < weighted w C I :=
  Rat.mul_pos (prod_pos h) p.det_pos

private theorem shifted_step {i : α} {I : List α} (d : i ∉ I)
    (w : α → Rat) (C : Matrix α α) :
    ∀ j ∈ I, ∀ k ∈ I, schur (shifted w C) i i j k = shifted w (step w C i) j k := by
  intro j hj k hk
  have ej : j ≠ i := by grind
  have ek : i ≠ k := by grind
  simp only [schur,shifted,step,δ_zero ej,δ_zero ek,δ_self,Rat.one_mul,
    Rat.zero_mul,Rat.zero_add]
  grind

theorem pd_step {i : α} {I : List α} (d : i ∉ I) (w : α → Rat) (C : Matrix α α) :
    PD (shifted w C) (i::I) ↔
      0 < (w i)⁻¹ + C i i ∧ PD (shifted w (step w C i)) I := by
  rw [pd_cons,shifted_self]
  exact ⟨fun h => ⟨h.1,h.2.congr (shifted_step d w C)⟩,
    fun h => ⟨h.1,h.2.congr fun j hj k hk => (shifted_step d w C j hj k hk).symm⟩⟩

theorem weighted_step {i : α} {I : List α} (d : i ∉ I) {w : α → Rat} {C : Matrix α α}
    (p : PD (shifted w C) (i::I)) :
    weighted w C (i::I) = w i * shifted w C i i * weighted w (step w C i) I := by
  have h := (pd_cons _ _ _).mp p
  unfold weighted det
  rw [prod_cons,pivot _ _ _ _ _ (Rat.ne_of_gt h.1), minor_congr (shifted_step d w C)]
  grind

theorem pd_sweep {P I : List α} (d : (P ++ I).Nodup) {w : α → Rat} {C : Matrix α α}
    (p : PD (shifted w C) P) :
    PD (shifted w C) (P ++ I) ↔ PD (shifted w (sweep w C P)) I := by
  induction P generalizing C with
  | nil => exact Iff.rfl
  | cons i P ih =>
    rw [List.cons_append] at d ⊢
    obtain ⟨h,g⟩ := List.nodup_cons.mp d
    obtain ⟨a,b⟩ := (pd_step (i := i) (I := P) (by grind) w C).mp p
    rw [pd_step h, and_iff_right a,sweep,ih g b]

theorem weighted_sweep {P I : List α} (d : (P ++ I).Nodup) {w : α → Rat} {C : Matrix α α}
    (p : PD (shifted w C) (P ++ I)) :
    weighted w C (P ++ I) = weighted w C P * weighted w (sweep w C P) I := by
  induction P generalizing C with
  | nil => simp [weighted,sweep]
  | cons i P ih =>
    rw [List.cons_append] at d p ⊢
    obtain ⟨h,g⟩ := List.nodup_cons.mp d
    have q := (pd_step h w C).mp p
    have r : PD (shifted w C) (i::P) := PD.append_left (I := I) p
    rw [weighted_step h p,weighted_step (by grind) r,ih g q.2,sweep]
    simp only [Rat.mul_assoc]

theorem weighted_single {w : α → Rat} (C : Matrix α α) {i : α} (h : 0 < w i) :
    weighted w C [i] = 1 + w i * C i i := by
  rw [weighted_eq (by simpa using h)]
  simp [det,expand,lap_cons,Rat.sub_eq_add_neg,Rat.add_zero]

theorem weighted_pair {w : α → Rat} {C : Matrix α α} (s : Symmetric C)
    {i j : α} (ne : i ≠ j) (hi : 0 < w i) (hj : 0 < w j) :
    weighted w C [i,j] = (1 + w i * C i i) * (1 + w j * C j j) -
       w i * w j * (C i j * C i j) := by
  rw [weighted_eq (by simp [hi,hj])]
  simp only [det,expand,lap_cons,δ_self,δ_zero ne,δ_zero (Ne.symm ne),lap_nil,
    minor_empty,s j i]
  grind

end FJ.MaxDet
