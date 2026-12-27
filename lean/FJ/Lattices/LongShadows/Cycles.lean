import FJ.Lattices.LongShadows.CyclesBinary
import FJ.Lattices.LongShadows.CyclesCount
import FJ.Lattices.LongShadows.CircuitsTriangles

/-!
# Excluding labels of higher order

Combine the path restrictions and the support inequality with the
classification of the order-two labels. The counting argument applies
to an arbitrary number of positions, including the empty list.
-/

namespace FJ.Lattices.LongShadows

open Classical Circuits

variable {m k : Nat} {H : IntVec m → Prop}

/-- At equality every label is binary and the leading list consists
entirely of independent triangles. -/
theorem LabelPaths.triangles (paths : LabelPaths H k) (hm : m = 3*k)
    (bound : LabelSupportBound H k) (blocks : BinaryBlocks H) :
    (∀ i, Two H i) ∧ blocks.singles = [] ∧ blocks.triangles.length = k := by
  obtain ⟨K, R, B, p, hf, flip⟩ := LabelBinary.binary_path paths blocks
  let T := blocks.triangles.map Prod.fst
  let A := blocks.singles ++ T
  let S := blocks.singles ++ blocks.triangles.flatMap row
  let I := R ++ A
  let O := labelOutside I
  let active := I.filter fun i => decide (¬ LabelCanFlip H I i)
  let binary := O.filter fun i => decide (Two H i)
  let higher := O.filter fun i => decide (¬Two H i)
  have hn : I.Nodup := (p.nodup paths.subgroup).1
  have ha : A.Nodup := (List.nodup_append.mp hn).2.1
  have ht : T.Nodup := (List.nodup_append.mp ha).2.1
  have hAI : A ⊆ I := fun _ h => List.mem_append.mpr (.inr h)
  have hAS : A ⊆ S := by
    intro i hi
    rcases List.mem_append.mp hi with hi | hi
    · exact List.mem_append.mpr (.inl hi)
    obtain ⟨t, h, rfl⟩ := List.mem_map.mp hi
    exact List.mem_append.mpr (.inr (List.mem_flatMap_of_mem h (by simp [row])))
  have hT : T ⊆ I := fun _ h => hAI (List.mem_append.mpr (.inr h))
  have hactive : active.length + T.length ≤ I.length := by
    have nd : (active ++ T).Nodup := by
      refine List.nodup_append.mpr ⟨hn.filter _, ht, ?_⟩
      rintro i hi j hj rfl
      obtain ⟨t, h, rfl⟩ := List.mem_map.mp hj
      exact of_decide_eq_true (List.mem_filter.mp hi).2 (flip t h)
    rw [← List.length_append]
    apply nd.length_le_of_subset
    intro i hi
    exact (List.mem_append.mp hi).elim (fun h => (List.mem_filter.mp h).1) (fun h => hT h)
  have hbinary : A.length + binary.length ≤ S.length := by
    have nd : (A ++ binary).Nodup := by
      refine List.nodup_append.mpr ⟨ha, (labelOutside_nodup I).filter _, ?_⟩
      rintro i hi j hj rfl
      exact mem_labelOutside.mp (List.mem_filter.mp hj).1 (hAI hi)
    rw [← List.length_append]
    apply nd.length_le_of_subset
    intro i hi
    rcases List.mem_append.mp hi with hi | hi
    · exact hAS hi
    · exact (blocks.cover i).mpr (of_decide_eq_true (List.mem_filter.mp hi).2)
  have hcover : O.length ≤ binary.length + higher.length := by
    rw [← List.length_append]
    apply (labelOutside_nodup I).length_le_of_subset
    intro i hi
    by_cases h : Two H i
    · exact List.mem_append.mpr (.inl (List.mem_filter.mpr ⟨hi, decide_eq_true h⟩))
    · exact List.mem_append.mpr (.inr (List.mem_filter.mpr ⟨hi, decide_eq_true h⟩))
  have hhigh : higher.length ≤ active.length := paths.high_order_bound hm bound p hf
  have hI : I.length = k := paths.count p hf
  have hO : I.length + O.length = m := labelOutside_length hn
  have hA := ha.length_le_of_subset hAI
  have hlt : T.length = blocks.triangles.length := List.length_map _
  have hla : A.length = blocks.singles.length + T.length := List.length_append
  have hls : S.length = blocks.singles.length + 3 * blocks.triangles.length := by
    unfold S
    rw [List.length_append, length_rows]
  have hfull : S.length = m := by omega
  refine ⟨?_, List.length_eq_zero_iff.mp (by omega), by omega⟩
  intro i
  apply (blocks.cover i).mp
  apply Classical.byContradiction
  intro h
  have nd : (i :: S).Nodup := List.nodup_cons.mpr ⟨h, blocks.nodup⟩
  have he := nd.length_le_of_subset (l₂ := List.finRange m) fun j _ => List.mem_finRange j
  rw [List.length_cons, List.length_finRange, hfull] at he
  omega

end FJ.Lattices.LongShadows
