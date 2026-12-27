import FJ.Combinatorics.PartialHadamards.SignsBasic

/-!
Rows are kept with their actual order and orientation. Completion means appending
rows to the given list. A column sign change is its own inverse, so it preserves
completion in both directions.
-/

namespace FJ.Combinatorics.PartialHadamards
open FJ.Lattices.LongShadows

variable {m n : Nat} {L : List (IntVec n)} {x y : IntVec n}

/-- A partial Hadamard matrix of width `n`. -/
structure IsPartialHadamard (L : List (IntVec n)) : Prop where
  sign : ∀ x ∈ L, IsSign x
  orth : L.Pairwise (fun x y => dotI x y = 0)

/-- Completion keeps all prescribed rows exactly. -/
def Completable (L : List (IntVec n)) : Prop :=
  ∃ R, IsPartialHadamard (L ++ R) ∧ (L ++ R).length = n

/-- The row module modulo `m`. -/
def rowSpan (m : Nat) (L : List (IntVec n)) : ModCode m n :=
  ModCode.span m (· ∈ L)

theorem mem_rowSpan (m : Nat) (hx : x ∈ L) : x ∈ rowSpan m L :=
  ModCode.mem_span m (P := (· ∈ L)) hx

theorem rowSpan_le {E : ModCode m n} (h : ∀ x ∈ L, x ∈ E) : rowSpan m L ≤ E :=
  ModCode.span_le fun {_} hx => h _ hx

namespace IsPartialHadamard

theorem orth_of_ne (hL : IsPartialHadamard L) (hx : x ∈ L) (hy : y ∈ L) (hne : x ≠ y) :
    dotI x y = 0 := by
  induction L with
  | nil => simp at hx
  | cons a L ih =>
    obtain ⟨ha, hp⟩ := List.pairwise_cons.mp hL.orth
    rcases List.mem_cons.mp hx with rfl | hx <;>
      rcases List.mem_cons.mp hy with h | hy
    · exact (hne h.symm).elim
    · exact ha _ hy
    · rw [dotI_comm, h]
      exact ha _ hx
    · exact ih ⟨fun _ h => hL.sign _ (List.mem_cons_of_mem _ h), hp⟩ hx hy

theorem nodup (hL : IsPartialHadamard L) (hn : 0 < n) : L.Nodup := by
  apply List.Pairwise.imp_of_mem _ hL.orth
  intro x y hx _ hxy he
  subst y
  rw [(hL.sign _ hx).dot_self] at hxy
  omega

theorem rowSpan_isIsotropic (hL : IsPartialHadamard L) (hn : n = 4*m) :
    (rowSpan m L).IsIsotropic := by
  apply ModCode.span_isIsotropic
  intro x y hx hy
  by_cases he : x = y
  · subst y
    rw [(hL.sign _ hx).dot_self, hn, Int.natCast_mul]
    exact Int.dvd_mul_left _ _
  · rw [hL.orth_of_ne hx hy he]
    exact Int.dvd_zero _

theorem isRow_of_mem (hL : IsPartialHadamard L) (hone : ones n ∈ L)
    {E : ModCode m n} (hle : rowSpan m L ≤ E) (hx : x ∈ L) : IsRow E x := by
  refine ⟨hle (mem_rowSpan m hx), hL.sign _ hx, ?_⟩
  by_cases he : x = ones n
  · exact Or.inr (Or.inl he)
  · exact Or.inl ((dotI_ones_right x).symm.trans (hL.orth_of_ne hx hone he))

end IsPartialHadamard

/-- Change column signs by a fixed sign vector. -/
def flipColumns (a x : IntVec n) : IntVec n := fun i => a i * x i

theorem IsSign.flipColumns (ha : IsSign x) (hb : IsSign y) :
    IsSign (flipColumns x y) := by
  intro i
  rcases ha i with hx | hx <;> rcases hb i with hy | hy <;>
    simp [PartialHadamards.flipColumns, hx, hy]

theorem flipColumns_self (hx : IsSign x) : flipColumns x x = ones n := by
  funext i
  rcases hx i with h | h <;> simp [flipColumns, ones, h]

theorem flipColumns_involutive (hx : IsSign x) (y : IntVec n) :
    flipColumns x (flipColumns x y) = y := by
  funext i
  rcases hx i with h | h <;> simp [flipColumns, h]

theorem dotI_flipColumns {a : IntVec n} (ha : IsSign a) (x y : IntVec n) :
    dotI (flipColumns a x) (flipColumns a y) = dotI x y := by
  apply sumFinInt_congr
  intro i
  rcases ha i with h | h <;> simp [flipColumns, h, Int.neg_mul_neg]

theorem IsPartialHadamard.map_flipColumns (hL : IsPartialHadamard L) (hx : IsSign x) :
    IsPartialHadamard (L.map (flipColumns x)) := by
  refine ⟨?_, hL.orth.map _ (fun a b hab => (dotI_flipColumns hx a b).trans hab)⟩
  intro y hy
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
  exact hx.flipColumns (hL.sign z hz)

theorem IsPartialHadamard.ones_mem_map (hL : IsPartialHadamard L) (hx : x ∈ L) :
    ones n ∈ L.map (flipColumns x) :=
  List.mem_map.mpr ⟨x, hx, flipColumns_self (hL.sign x hx)⟩

theorem Completable.map_flipColumns (hL : Completable L) (hx : IsSign x) :
    Completable (L.map (flipColumns x)) := by
  obtain ⟨R, hp, hn⟩ := hL
  refine ⟨R.map (flipColumns x), ?_, ?_⟩
  · rw [← List.map_append]
    exact hp.map_flipColumns hx
  · rw [← List.map_append, List.length_map, hn]

theorem completable_map_iff (hx : IsSign x) :
    Completable (L.map (flipColumns x)) ↔ Completable L := by
  refine ⟨fun h => ?_, fun h => h.map_flipColumns hx⟩
  have hh := h.map_flipColumns hx
  rw [List.map_map, show flipColumns x ∘ flipColumns x = id from
    funext (flipColumns_involutive hx), List.map_id] at hh
  exact hh

end FJ.Combinatorics.PartialHadamards
