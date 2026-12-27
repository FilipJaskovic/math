import FJ.Combinatorics.PartialHadamards.PairedSigns

/-!
# Counting paired rows

There are exactly two rows per normalized nonconstant word. The first coordinate
distinguishes the word from a quarter turn, and the two zero sums exclude both
constant lines.
-/

namespace FJ.Combinatorics.PartialHadamards.Paired

open FJ.Lattices.LongShadows

variable {m r ν : Nat} {U : ModCode m ν}
  {p : IntVec (ν + ν)} {z t : IntVec ν × IntVec ν}

theorem ones_ne_second (hn : 0 < ν) : ones (ν + ν) ≠ second ν := by
  intro he
  have hh := congrArg sumFinInt he
  rw [sum_ones, second_sum] at hh
  omega

theorem Word.ne_turn (hz : Word r U z) (ht : Word r U t) (hn : 0 < ν) :
    realRow z ≠ realRow (turn t) := by
  intro he
  have h := realRow_inj he
  let i : Fin ν := ⟨0, hn⟩
  have ha := (hz.norm i rfl).1
  have hb := (ht.norm i rfl).2
  rw [h] at ha
  change -t.2 i = 1 at ha
  omega

theorem Word.nonconstant (hz : Word r U z) (hn : 0 < ν)
    (hp : p = realRow z ∨ p = realRow (turn z)) :
    p ≠ ones (ν + ν) ∧ p ≠ second ν := by
  have hs : sumFinInt p = 0 ∧ dotI p (second ν) = 0 := by
    rcases hp with rfl | rfl
    · rw [realRow_sum, realRow_dot_second, hz.sumA, hz.sumB]
      exact ⟨rfl, rfl⟩
    · rw [realRow_sum, realRow_dot_second]
      change 2 * sumFinInt (fun i => -z.2 i) = 0 ∧ 2 * sumFinInt z.1 = 0
      rw [sumFinInt_neg, hz.sumB, hz.sumA]
      exact ⟨rfl, rfl⟩
  constructor
  · intro he
    rw [he, sum_ones] at hs
    omega
  · intro he
    rw [he, (second_sign ν).dot_self] at hs
    omega

/-- The two normalized rows per word, indexed by the orientation at infinity. -/
def wordRows (X : List (IntVec ν × IntVec ν)) : List (IntVec (ν + ν)) :=
  X.map realRow ++ X.map (fun z => realRow (turn z))

theorem mem_wordRows {X : List (IntVec ν × IntVec ν)} :
    p ∈ wordRows X ↔ ∃ z ∈ X, p = realRow z ∨ p = realRow (turn z) := by
  rw [wordRows, List.mem_append, List.mem_map, List.mem_map]
  constructor
  · rintro (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
    · exact ⟨z, hz, .inl rfl⟩
    · exact ⟨z, hz, .inr rfl⟩
  · rintro ⟨z, hz, rfl | rfl⟩
    · exact .inl ⟨z, hz, rfl⟩
    · exact .inr ⟨z, hz, rfl⟩

private theorem encoded_nodup (X : List (IntVec ν × IntVec ν)) (hX : X.Nodup)
    (hs : ∀ z, z ∈ X ↔ Word r U z) (hn : 0 < ν) :
    (ones (ν + ν) :: second ν :: wordRows X).Nodup := by
  have hnc : ∀ p ∈ wordRows X, p ≠ ones (ν + ν) ∧ p ≠ second ν := by
    intro p hp
    obtain ⟨z, hz, he⟩ := mem_wordRows.mp hp
    exact ((hs z).mp hz).nonconstant hn he
  rw [List.nodup_cons, List.mem_cons, List.nodup_cons]
  refine ⟨fun h => h.elim (ones_ne_second hn) (fun hp => (hnc _ hp).1 rfl),
    fun hp => (hnc _ hp).2 rfl, ?_⟩
  rw [wordRows, List.nodup_append]
  refine ⟨nodup_map_on hX (fun _ _ _ _ he => realRow_inj he),
    nodup_map_on hX (fun _ _ _ _ he => turn_inj (realRow_inj he)), ?_⟩
  intro p hp q hq
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hp
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hq
  exact ((hs z).mp hz).ne_turn ((hs t).mp ht) hn

namespace Root

variable (h : Root m r) (hm : 3 ≤ m) (hν : ν = 2 * m)
    (hu : ones ν ∈ U) (hv : ones ν ∈ U.perp)
    (X : List (IntVec ν × IntVec ν)) (hX : X.Nodup) (hs : ∀ z, z ∈ X ↔ Word r U z)
include h hm hν hu hv hX hs

theorem rows_perm :
    (rows (E r U)).Perm (ones (ν + ν) :: second ν :: wordRows X) := by
  apply (List.perm_ext_iff_of_nodup (rows_nodup _) (encoded_nodup X hX hs (by omega))).mpr
  intro p
  rw [List.mem_cons, List.mem_cons, mem_wordRows]
  constructor
  · intro hp
    rcases h.rows_cases hm hν hu hv hp with he | he | ⟨z, hz, he⟩
    · exact .inl he
    · exact .inr (.inl he)
    · exact .inr (.inr ⟨z, (hs z).mpr hz, he⟩)
  · rintro (rfl | rfl | ⟨z, hz, rfl | rfl⟩)
    · exact (h.isCode hu hv).ones_mem_rows
    · exact second_mem_rows r hu hv
    · exact ((hs z).mp hz).first_mem_rows h
    · exact ((hs z).mp hz).turn_mem_rows h

/-- Count from any duplicate-free enumeration of normalized nonconstant words. -/
theorem t_eq : (E r U).t = 2 + 2 * X.length := by
  unfold ModCode.t
  rw [(h.rows_perm hm hν hu hv X hX hs).length_eq]
  simp only [wordRows, List.length_cons, List.length_append, List.length_map]
  omega

end Root
end FJ.Combinatorics.PartialHadamards.Paired
