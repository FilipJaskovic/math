import FJ.Combinatorics.MaximalDeterminants.Elimination

/-! The determinant of a diagonal matrix with a rank-one increment. -/

namespace FJ.MaxDet

variable {α β : Type}

theorem minor_zero_col {A : Matrix α β} {I : List α} {j : β} (J : List β)
    (h : ∀ i ∈ I, A i j = 0) : minor A I (j::J) = 0 := by
  rw [expand_column]
  exact lap_zero _ h

theorem minor_isolated {A : Matrix α β} {I : List α} (i : α) (j : β) (J : List β)
    (h : ∀ k ∈ I, A k j = 0) : minor A (i::I) (j::J) = A i j * minor A I J := by
  rw [expand,lap_cons,show (fun u => minor A I (j::u)) = (fun _ => 0)
    from funext (fun u => minor_zero_col u h),lap_zero_right]
  grind

variable [DecidableEq α]

def replaceRow (A : Matrix α β) (i : α) (f : β → Rat) : Matrix α β :=
  fun k => if i = k then f else A k

theorem replaceRow_other {l : List α} {i : α} (h : i ∉ l) (A : Matrix α β) (f : β → Rat) :
    l.map (replaceRow A i f) = l.map A := by
  apply List.map_congr_left
  intro j hj
  exact if_neg (by grind)

theorem identity_row {P I : List α} {i : α} (h : (P ++ i::I).Nodup) (f : α → Rat) :
    volume (P.map δ ++ f :: I.map δ) (P ++ i :: I) = f i := by
  have pm : (P ++ i :: I).Perm (i::(P ++ I)) := List.perm_middle
  obtain ⟨hi,d⟩ := List.nodup_cons.mp (pm.nodup h)
  simp only [List.mem_append,not_or] at hi
  let A := replaceRow δ i f
  have af : A i = f := by simp [A,replaceRow]
  have e : (P ++ i::I).map A = P.map δ ++ f :: I.map δ := by
    rw [List.map_append,List.map_cons,af,replaceRow_other hi.1,replaceRow_other hi.2]
  rw [← e]
  change det A (P ++ i::I) = f i
  rw [simultaneous_perm pm]
  unfold det
  rw [minor_isolated i i (P ++ I) (by
    intro k hk
    have ne : i ≠ k := by grind
    simp [A,replaceRow,ne,δ,Ne.symm ne])]
  have h' : minor A (P ++ I) (P ++ I) = 1 := by
    change volume ((P ++ I).map A) (P ++ I) = 1
    rw [replaceRow_other (i := i) (by simp [hi])]
    exact det_id d
  rw [h',af,Rat.mul_one]

private theorem rankOne_tail (P I : List α) (d : (P ++ I).Nodup)
    (x f : α → Rat) :
    volume (P.map δ ++ I.map (fun i j => δ i j + x i * f j)) (P ++ I) =
      1 + dot I x f := by
  induction I generalizing P with
  | nil =>
    simp only [List.map_nil,List.append_nil] at d ⊢
    rw [show volume (P.map δ) P = 1 from det_id d]
    simp [dot,Rat.add_zero]
  | cons i I ih =>
    let U := I.map (fun k j => δ k j + x k * f j)
    have h := volume_linear (P.map δ) U (δ i) f 1 (x i) (P ++ i :: I)
    simp only [Rat.one_mul] at h
    rw [List.map_cons,h]
    have sh := shear (P.map δ ++ [f]) f (by simp) I δ x (P ++ i :: I)
    simp only [List.append_assoc,List.singleton_append] at sh
    have e := ih (P ++ [i]) (by simpa only [List.append_assoc,List.singleton_append] using d)
    simp only [List.map_append,List.map_cons,List.map_nil,List.append_assoc,List.singleton_append] at e
    unfold U
    rw [e,sh,identity_row d]
    simp only [dot, total_cons]; grind

theorem det_rankOne {I : List α} (d : I.Nodup) (x f : α → Rat) :
    det (fun i j => δ i j + x i * f j) I = 1 + dot I x f :=
  rankOne_tail [] I d x f

def diag (a : α → Rat) : Matrix α α := fun i j => a i * δ i j

theorem det_diag {I : List α} (d : I.Nodup) (a : α → Rat) :
    det (diag a) I = prod I a := by
  unfold det diag
  rw [scale_rows I δ a I,show minor δ I I = 1 from det_id d,Rat.mul_one]

theorem det_diagonal_update {I : List α} (d : I.Nodup) (a x y : α → Rat)
    (h : ∀ i ∈ I, a i ≠ 0) :
    det (fun i j => diag a i j + x i * y j) I =
      prod I a * (1 + total I (fun i => x i / a i * y i)) := by
  let B : Matrix α α := fun i j => δ i j + x i / a i * y j
  have e : det (fun i j => diag a i j + x i * y j) I = minor (fun i j => a i * B i j) I I := by
    apply minor_congr
    intro i hi j _
    unfold diag B
    have := Rat.div_mul_cancel (a := x i) (h i hi)
    grind
  rw [e,scale_rows I B a I]
  exact congrArg (prod I a * ·) (det_rankOne d (fun i => x i / a i) y)

theorem det_const_update {I : List α} (d : I.Nodup) (a b : Rat) (h : a ≠ 0) :
    det (fun i j => a * δ i j + b) I = a ^ I.length * (1 + I.length * (b / a)) := by
  have t := det_diagonal_update d (fun _ => a) (fun _ => b) (fun _ => 1) (fun _ _ => h)
  simpa [diag] using t

end FJ.MaxDet
