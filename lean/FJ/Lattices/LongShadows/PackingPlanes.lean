import FJ.Lattices.LongShadows.PackingSelector
import FJ.Lattices.LongShadows.CircuitsTriangles
import FJ.Lattices.LongShadows.CircuitsWords

/-!
# The planes seen by a character

A functional on a union of planes has even weight, so the possible
positive weights after selection are bounded by half the original weight.
For a character on the full list we select exactly those planes on which
it has two negatives. Their union is closed.
-/

namespace FJ.Lattices.LongShadows.IntLattice.LeadingList.Bulk

open Classical FJ.BinaryShadows Circuits

variable {m n : Nat} {L : IntLattice n} {a b w : IntVec n}
  {T : L.LeadingList a b w m} {P : List (Fin m)}

variable {k : Nat} {H : IntVec m → Prop} {c : Word m}

theorem on_full (x : Word m) : On (List.finRange m) x := fun i _ => List.mem_finRange i

def evens (t : Nat) := (List.range (t / 2)).map fun j => 2 * (j + 1)

theorem evens_length (t : Nat) : 2 * (evens t).length ≤ t := by
  simp only [evens, List.length_map, List.length_range]
  omega

theorem even_weights (h : H (bits (flag P))) (c : Word m) :
    Weights H P c (evens (weight c)) := by
  intro x hx hxc
  have hb : Below x (flag P) := fun i hi => by simp [flag, hx.1 i hi]
  have he := hb.dot_iff.mp (hx.2 _ (flag_on _) h)
  have hle : weight x ≤ weight c := size_mono hxc
  by_cases hz : weight x = 0
  · exact Or.inl hz
  · exact Or.inr (List.mem_map.mpr ⟨weight x / 2 - 1, List.mem_range.mpr (by omega), by omega⟩)

theorem restrict_char (hc : Functional H (List.finRange m) c) (h : On P c) :
    Functional H P c := ⟨h, fun x _ => hc.2 x (on_full x)⟩

theorem full_relation (U : Triangles H k) : H (bits (flag (List.finRange m))) := by
  apply (U.rel _).mpr
  intro i j j'
  simp [flag]

private theorem filter_even (hc : Functional H (List.finRange m) c)
    (hp : P.Nodup) (h : H (bits (flag P))) : (P.filter c).length % 2 = 0 := by
  have hn : size (fun i => flag P i = true ∧ c i = true) = (P.filter c).length := by
    rw [← size_of_list (P.filter c) (hp.filter _)]
    apply size_eq
    intro i
    simp [flag]
  have he := hc.2 _ (on_full _) h
  rw [dot_comm, dot, hn, decide_eq_false_iff_not] at he
  omega

variable (U : Triangles H k)

/-- Membership in a plane on which the character is nontrivial. -/
private def activeAt (c : Word m) (l : Fin m) : Prop :=
  ∃ i, l ∈ U.plane i ∧ (U.plane i).filter c ≠ []

noncomputable def selected (c : Word m) : List (Fin m) := indices (activeAt U c)

private theorem active_iff {l : Fin m} {i : Fin k} (hl : l ∈ U.plane i) :
    activeAt U c l ↔ (U.plane i).filter c ≠ [] := by
  constructor
  · rintro ⟨j, hj, h⟩
    rwa [U.plane_unique hl hj]
  · exact fun h => ⟨i, hl, h⟩

theorem selected_nodup (c : Word m) : (selected U c).Nodup := nodup_indices _

theorem selected_on (c : Word m) : On (selected U c) c := by
  intro l hl
  obtain ⟨i, j, rfl⟩ := U.exists_index l
  exact mem_indices.mpr ⟨i, U.mem_plane i j, fun h =>
    (List.filter_eq_nil_iff.mp h _ (U.mem_plane i j)) hl⟩

theorem selected_plane (c : Word m) (i : Fin k) (j : Fin 3) :
    U.t i j ∈ selected U c ↔ (U.plane i).filter c ≠ [] :=
  mem_indices.trans (active_iff U (U.mem_plane i j))

theorem selected_closed (c : Word m) : Closed H (selected U c) :=
  U.closed_of_union _ fun i j j' h => (selected_plane U c i j').mpr ((selected_plane U c i j).mp h)

theorem selected_relation (c : Word m) : H (bits (flag (selected U c))) := by
  apply (U.rel _).mpr
  intro i j j'
  exact Bool.eq_iff_iff.mpr (by simp only [flag, decide_eq_true_eq, selected_plane])

private theorem plane_count (hc : Functional H (List.finRange m) c) (i : Fin k) :
    2 * ((U.plane i).filter fun l => decide (activeAt U c l)).length =
      3 * ((U.plane i).filter c).length := by
  by_cases h : (U.plane i).filter c = []
  · rw [List.filter_eq_nil_iff.mpr (fun l hl => by
      simp [active_iff U hl, h]), h]
    rfl
  · have he := filter_even hc (U.nodup i) (U.plane_mem i)
    have hle := List.length_filter_le c (U.plane i)
    have hne := mt List.length_eq_zero_iff.mp h
    have hl : (U.plane i).length = 3 := rfl
    rw [List.filter_eq_self.mpr (fun l hl => decide_eq_true ((active_iff U hl).mpr h))]
    omega

/-- Two negative signs for each selected triangle. -/
theorem selected_length (hc : Functional H (List.finRange m) c) :
    2 * (selected U c).length = 3 * weight c := by
  have hw : weight c = ((List.finRange m).filter c).length := by
    rw [← size_of_list _ ((List.nodup_finRange m).filter c)]
    apply size_eq
    intro l
    simp
  have hp : (List.finRange m).Perm ((List.finRange k).flatMap U.plane) := U.perm
  unfold selected indices
  rw [hw, (hp.filter _).length_eq, (hp.filter c).length_eq]
  induction List.finRange k with
  | nil => rfl
  | cons i l ih =>
    rw [List.flatMap_cons, List.filter_append, List.filter_append, List.length_append,
      List.length_append]
    have := plane_count U hc i
    omega

end FJ.Lattices.LongShadows.IntLattice.LeadingList.Bulk
