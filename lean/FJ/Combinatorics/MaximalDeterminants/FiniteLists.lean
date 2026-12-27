import FJ.Combinatorics.MaximalDeterminants.SamplingTheorem

/-! Counting lists, sublists and batches without assuming an ordering of labels. -/

namespace FJ.MaxDet

variable {α β : Type} {I : List α} {G : List β} {l : List α} {m n : Nat}

def words (I : List α) : Nat → List (List α)
  | 0 => [[]]
  | k+1 => (pairs I (words I k)).map (fun p => p.1 :: p.2)

@[simp] theorem word_length (I : List α) (m : Nat) : (words I m).length = I.length^m := by
  induction m with
  | zero => simp [words]
  | succ m ih => rw [words,List.length_map,length_pairs,ih,Nat.pow_succ,Nat.mul_comm]

@[simp] theorem mem_words : l ∈ words I m ↔ l.length = m ∧ l ⊆ I := by
  induction m generalizing l with
  | zero => simp [words]; grind
  | succ m ih =>
    cases l with
    | nil => simp [words]
    | cons x l => simp [words,ih,List.cons_subset]; grind

def subsets : List α → List (List α)
  | [] => [[]]
  | i::I => subsets I ++ (subsets I).map (i::·)

@[simp] theorem subsets_length (I : List α) : (subsets I).length = 2^I.length := by
  induction I <;> simp [subsets, *,Nat.pow_succ] <;> omega

theorem filter_mem (I : List α) (p : α → Bool) : I.filter p ∈ subsets I := by
  induction I with
  | nil => simp [subsets]
  | cons i I ih =>
    rw [List.filter_cons,subsets]
    split
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨_,ih,rfl⟩)
    exact List.mem_append_left _ ih

theorem total_flatten (L : List (List α)) (f : α → Rat) :
    total L.flatten f = total L (fun l => total l f) := by
  induction L <;> simp [total_append, *]

theorem batch_length {D : List (List α)} (h : D ∈ words (words I m) n) :
    D.flatten.length = n*m ∧ D.flatten ⊆ I := by
  obtain ⟨e,s⟩ := mem_words.mp h
  clear h
  subst n
  induction D with
  | nil => simp
  | cons l D ih =>
    obtain ⟨u,t⟩ := List.cons_subset.mp s
    obtain ⟨a,b⟩ := ih t
    obtain ⟨r,z⟩ := mem_words.mp u
    rw [List.flatten_cons,List.length_append,r,a,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact ⟨rfl,List.append_subset.mpr ⟨z,b⟩⟩

theorem total_indicator (I : List α) (p : α → Bool) :
    total I (fun i => if p i then 1 else 0) = (I.filter p).length := by
  rw [← total_filter I p (fun _ => 1),total_const,Rat.mul_one]

theorem changes_count {f : α → Rat} (h : ∀ i ∈ I, Integral (f i)) :
    ((I.filter (fun i => decide (f i ≠ 0))).length : Rat) ≤ dot I f f := by
  rw [← total_indicator]
  apply total_mono
  intro i hi
  split
  · exact (h i hi).unit_gap (of_decide_eq_true (by assumption))
  exact sq_nonneg _

end FJ.MaxDet
