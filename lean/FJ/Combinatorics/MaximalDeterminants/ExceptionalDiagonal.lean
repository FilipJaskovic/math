import FJ.Combinatorics.MaximalDeterminants.LocalRecovery

/-! Discarding exceptional diagonal entries in the rank comparison. -/

namespace FJ.MaxDet

variable {α β : Type} [DecidableEq α] {I : List α} {J : List β} {A B : Matrix α β}
  {v u : Rat}

def dropRows (W : List α) (B : Matrix α β) := fun i j => if i ∈ W then 0 else B i j

def dropDiag (W : List α) (D : α → Rat) := fun i => if i ∈ W then 0 else D i

theorem drop_error (W : List α) (I : List α) (J : List β) (B : Matrix α β) (D : α → Rat) :
    gramError I J (dropRows W B) (dropDiag W D) ≤ gramError I J B D := by
  apply total_mono
  intro i _
  apply total_mono
  intro j _
  let Y := subM (gram J (dropRows W B)) (diag (dropDiag W D))
  let X := subM (gram J B) (diag D)
  change Y i j*Y i j ≤ X i j*X i j
  by_cases a : i ∈ W
  · have f : Y i j = 0 := by simp [Y,gram,mm,dropRows,subM,diag,dropDiag,a]; grind
    rw [f,Rat.mul_zero]; exact sq_nonneg _
  by_cases b : j ∈ W
  · have f : i ≠ j := by grind
    have e : Y i j = 0 := by simp [Y,gram,mm,dropRows,transpose,subM,diag,b,δ_zero f]; grind
    rw [e,Rat.mul_zero]; exact sq_nonneg _
  have f : Y i j = X i j := by simp [Y,X,gram,mm,dropRows,transpose,subM,diag,dropDiag,a,b]
  rw [f]; exact Rat.le_refl

theorem transfer_except (d : I.Nodup) (U W : List α) (V : List β) (D : α → Rat)
    (h : ∀ i ∈ I, i ∉ U → ∀ j ∈ J, j ∉ V → A i j = B i j)
    (q : ∀ i ∈ I, i ∉ W → D i ≤ v) (p : 0 ≤ v) (hu : 0 ≤ u) {m : Nat}
    (l : m + U.length + W.length + V.length ≤ excess I J A (v+u)) :
    (m : Rat) * (u*u) ≤ gramError I J B D := by
  refine Rat.le_trans ?_ (drop_error W I J B D)
  refine transfer_lines (A := A) (v := v) d (U++W) V _ ?_ ?_ hu ?_
  · intro i hi y j hj x
    simp at y; simpa [dropRows,y.2] using h i hi y.1 j hj x
  · intro i hi
    unfold dropDiag; split
    · exact p
    exact q i hi (by assumption)
  rw [List.length_append]; omega

omit [DecidableEq α] in
theorem row_ceiling {S X : Matrix α β} {k n : Rat} (d : I.Nodup) (h : Signs S I J)
    (a : ∀ i ∈ I, ∀ j ∈ J, Integral (X i j)) (cost : energy I J (subM X S) ≤ k*n)
    (p : 0 < k) : ∃ W : List α, 16*(W.length : Rat) ≤ n ∧
      ∀ i ∈ I, i ∉ W → gram J X i i ≤ J.length + 48*k := by
  let W := I.filter fun i => decide (16*k < gram J (subM X S) i i)
  have f : total W (fun _ => 16*k) ≤ energy I J (subM X S) :=
    Rat.le_trans (total_mono (g := fun i => gram J (subM X S) i i)
      (fun i hi => Rat.le_of_lt (of_decide_eq_true (List.mem_filter.mp hi).2)))
      (total_subset (d.filter _) (fun _ hi => (List.mem_filter.mp hi).1) (fun _ _ => dot_nonneg _ _))
  rw [total_const] at f
  refine ⟨W,Rat.le_of_mul_le_mul_right (by grind) p,?_⟩
  intro i hi e
  have y := (integer_row (a i hi) (h i hi)).2
  change gram J X i i ≤ J.length + 3*gram J (subM X S) i i at y
  simp [W,hi] at e
  grind

end FJ.MaxDet
