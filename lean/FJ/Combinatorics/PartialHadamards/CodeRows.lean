import FJ.Combinatorics.PartialHadamards.Code
import FJ.Combinatorics.PartialHadamards.CodeRowsBasic
import FJ.Combinatorics.PartialHadamards.SignsRows

/-!
Extending prescribed rows. For a normalized matrix the span of its rows is
isotropic and contains the all-ones vector. Every self-dual extension counts
all its rows. Conversely we may append every unused line of that extension,
without changing any of the prescribed rows.
-/

namespace FJ.Combinatorics.PartialHadamards

open FJ.Lattices.LongShadows

variable {m n : Nat} {L : List (IntVec n)} {E : ModCode m n}

namespace IsPartialHadamard

theorem exists_extension (hL : IsPartialHadamard L) (hn : n = 4*m)
    (hodd : m%2 = 1) (hone : ones n ∈ L) :
    ∃ E : ModCode m n, E.IsCode ∧ rowSpan m L ≤ E :=
  ModCode.IsIsotropic.exists_isCode (hL.rowSpan_isIsotropic hn) hn hodd (mem_rowSpan m hone)

theorem exists_code (hL : IsPartialHadamard L) (hn : n = 4*m)
    (hodd : m%2 = 1) (hone : ones n ∈ L) :
    ∃ E : ModCode m n, E.IsCode ∧ ∀ x ∈ L, x ∈ E := by
  obtain ⟨E, hE, hle⟩ := hL.exists_extension hn hodd hone
  exact ⟨E, hE, fun _ hx => hle (mem_rowSpan m hx)⟩

theorem orient_subset (hL : IsPartialHadamard L) (hone : ones n ∈ L)
    (hle : rowSpan m L ≤ E) : L.map orient ⊆ rows E := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  exact (hL.isRow_of_mem hone hle hx).orient_mem

theorem orient_nodup (hL : IsPartialHadamard L) (hn : 0 < n) :
    (L.map orient).Nodup := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem _ hL.orth
  intro x y hx _ hxy he
  have hs : IsSign (orient x) := by
    unfold orient
    split
    · exact hL.sign _ hx
    · exact (hL.sign _ hx).neg
  have hz := orient_orth hxy
  rw [← he, hs.dot_self] at hz
  omega

theorem length_le_t (hL : IsPartialHadamard L) (hn : 0 < n)
    (hone : ones n ∈ L) (hle : rowSpan m L ≤ E) : L.length ≤ E.t := by
  have h := (hL.orient_nodup hn).length_le_of_subset (hL.orient_subset hone hle)
  rw [List.length_map] at h
  exact h

theorem r_le_missing (hL : IsPartialHadamard L) (hn : 0 < n)
    (hone : ones n ∈ L) (hle : rowSpan m L ≤ E) : E.r ≤ n - L.length :=
  Nat.sub_le_sub_left (hL.length_le_t hn hone hle) _

/-- An arbitrary nonempty partial Hadamard matrix admits a column normalization
whose lines are counted by a single code. -/
theorem counted_after_normalizing (hL : IsPartialHadamard L) (hn : n = 4*m)
    (hodd : m%2 = 1) {a : IntVec n} (ha : a ∈ L) :
    ∃ E : ModCode m n, E.IsCode ∧ rowSpan m (L.map (flipColumns a)) ≤ E ∧
      (L.map (flipColumns a)).map orient ⊆ rows E ∧ L.length ≤ E.t := by
  have hp := hL.map_flipColumns (hL.sign a ha)
  have ho := hL.ones_mem_map ha
  obtain ⟨E, hE, hle⟩ := hp.exists_extension hn hodd ho
  refine ⟨E, hE, hle, hp.orient_subset ho hle, ?_⟩
  simpa using hp.length_le_t (by omega) ho hle

theorem length_le (hL : IsPartialHadamard L) (hn : n = 4*m)
    (hm : 3 ≤ m) (hodd : m%2 = 1) : L.length ≤ n := by
  cases L with
  | nil => exact Nat.zero_le _
  | cons a L =>
    obtain ⟨E, hE, _, _, h⟩ := hL.counted_after_normalizing hn hodd (a := a) (by simp)
    exact Nat.le_trans h (hE.t_le hn hm hodd)

/-- Append exactly the unused counted lines. Since only the added signs are
oriented, the old matrix is a literal prefix of the result. -/
theorem extend_to_t (hL : IsPartialHadamard L) (hn : n = 4*m) (hm : 3 ≤ m)
    (hodd : m%2 = 1) (hone : ones n ∈ L) (hE : E.IsCode) (hle : rowSpan m L ≤ E) :
    ∃ R, R ⊆ rows E ∧ IsPartialHadamard (L ++ R) ∧ (L ++ R).length = E.t := by
  classical
  let used := L.map orient
  let R := (rows E).filter fun y => y ∉ used
  have hmem {y} : y ∈ R ↔ y ∈ rows E ∧ y ∉ used := by
    simp only [R, List.mem_filter, decide_eq_true_eq]
  have hsub : R ⊆ rows E := fun _ hy => (hmem.mp hy).1
  have hr : R.Nodup := (rows_nodup E).sublist List.filter_sublist
  have hu : used ⊆ rows E := hL.orient_subset hone hle
  have hnd : (used ++ R).Nodup :=
    List.nodup_append.mpr ⟨hL.orient_nodup (by omega), hr, fun _ hx _ hy he =>
      (hmem.mp hy).2 (he ▸ hx)⟩
  have hperm : (used ++ R).Perm (rows E) := by
    apply (List.perm_ext_iff_of_nodup hnd (rows_nodup E)).mpr
    intro x
    rw [List.mem_append, hmem]
    exact ⟨fun h => h.elim (fun h => hu h) (fun h => h.1),
      fun hx => (Classical.em (x ∈ used)).imp_right fun hy => ⟨hx, hy⟩⟩
  refine ⟨R, hsub, ⟨?_, ?_⟩, ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hL.sign _ hx
    · exact (mem_rows.mp (hsub hx)).1.2.1
  · rw [List.pairwise_append]
    refine ⟨hL.orth, List.Pairwise.imp_of_mem
      (fun hx hy hne => hE.rows_orth hn hm hodd (hsub hx) (hsub hy) hne) hr, ?_⟩
    intro x hx y hy
    have hu' : orient x ∈ used := List.mem_map.mpr ⟨x, hx, rfl⟩
    have hne : orient x ≠ y := fun he => (hmem.mp hy).2 (he ▸ hu')
    have h := hE.rows_orth hn hm hodd (hu hu') (hsub hy) hne
    unfold orient at h
    split at h
    · exact h
    · rw [dotI_neg_left] at h
      omega
  · have hh := hperm.length_eq
    simp only [used, List.length_append, List.length_map] at hh
    rw [List.length_append]
    exact hh

theorem completable_of_r_zero (hL : IsPartialHadamard L) (hn : n = 4*m)
    (hm : 3 ≤ m) (hodd : m%2 = 1) (hone : ones n ∈ L) (hE : E.IsCode)
    (hle : rowSpan m L ≤ E) (hr : E.r = 0) : Completable L := by
  obtain ⟨R, _, hp, hlen⟩ := hL.extend_to_t hn hm hodd hone hE hle
  have := hE.t_add_r hn hm hodd
  exact ⟨R, hp, by omega⟩

end IsPartialHadamard

end FJ.Combinatorics.PartialHadamards
