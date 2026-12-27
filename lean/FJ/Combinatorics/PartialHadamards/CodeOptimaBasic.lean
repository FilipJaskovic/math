import FJ.Combinatorics.PartialHadamards.CodeRows
import FJ.Combinatorics.PartialHadamards.ProductBound

/-!
The unrestricted row optimum is the minimum missing-row count over codes.
The prescribed-row question instead uses only extensions of a given module.
These facts, and the lower bound on the optimum, are independent of the
theta-series estimate.
-/

namespace FJ.Combinatorics.PartialHadamards
open FJ.Lattices.LongShadows Classical

variable {m n : Nat} {L : List (IntVec n)} {E : ModCode m n}

section ExtremalCounts

/-- The row count at any positive width is bounded by the dimension. -/
theorem IsPartialHadamard.length_le_width (hL : IsPartialHadamard L) (hn : 0 < n) :
    L.length ≤ n := by
  let U := IntLattice.stdLattice n
  have hp : (L.map ofInt).Pairwise (fun x y => U.bilin.dot x y = 0) := by
    apply hL.orth.map
    intro x y he
    change U.dotQ (ofInt x) (ofInt y) = 0
    rw [U.dotQ_ofInt, ← dotI_std, he]
    rfl
  have hb : IsOrthList U.bilin (L.map ofInt) := by
    constructor
    · intro z hz hzero
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
      have he := ofInt_inj (hzero.trans (ofInt_zero _).symm)
      have hd := (hL.sign _ hx).dot_self
      rw [he, dotI_zero_left] at hd
      omega
    · intro i j hne
      rcases Fin.lt_or_lt_of_ne hne with hlt | hlt
      · exact List.pairwise_iff_getElem.mp hp _ _ i.isLt j.isLt hlt
      · rw [U.bilin.dot_comm]
        exact List.pairwise_iff_getElem.mp hp _ _ j.isLt i.isLt hlt
  simpa using hb.length_le

private def rowGap (n r : Nat) : Prop :=
  ∃ L : List (IntVec n), IsPartialHadamard L ∧ L.length + r = n

private theorem leastGap (n : Nat) : ∃ r, rowGap n r ∧ ∀ k < r, ¬ rowGap n k :=
  exists_min_nat _ ⟨n, [], ⟨by simp, by simp⟩, by simp⟩

/-- The largest number of pairwise orthogonal sign rows at positive width `n`. -/
noncomputable def maxRows (n : Nat) : Nat := n - choose (leastGap n)

theorem maxRows_spec (hn : 0 < n) :
    (∃ L : List (IntVec n), IsPartialHadamard L ∧ L.length = maxRows n) ∧
    ∀ L : List (IntVec n), IsPartialHadamard L → L.length ≤ maxRows n := by
  obtain ⟨⟨A, hA, hlen⟩, hmin⟩ := choose_spec (leastGap n)
  unfold maxRows
  refine ⟨⟨A, hA, by omega⟩, fun L hL => ?_⟩
  have hle := hL.length_le_width hn
  have hgap : rowGap n (n - L.length) := ⟨L, hL, by omega⟩
  exact Nat.le_of_not_gt fun h => hmin _ (by omega) hgap

/-- The optimization domain is nonempty even when no rows are prescribed. -/
theorem ModCode.exists_isCode (hn : n = 4*m) (hodd : m%2 = 1) :
    ∃ E : ModCode m n, E.IsCode := by
  have hp : IsPartialHadamard [ones n] := by
    refine ⟨?_, by simp⟩
    intro x hx
    rw [List.mem_singleton.mp hx]
    exact fun _ => Or.inl rfl
  obtain ⟨E, hE, _⟩ := hp.exists_extension hn hodd (by simp)
  exact ⟨E, hE⟩

private def attained (f : ModCode m n → Nat) (k : Nat) : Prop :=
  ∃ E, E.IsCode ∧ f E = k

private noncomputable def minOnCodes (f : ModCode m n → Nat) : Nat :=
  if h : ∃ k, attained f k then choose (exists_min_nat _ h) else 0

private theorem minOnCodes_spec (f : ModCode m n → Nat)
    (hn : n = 4*m) (hodd : m%2 = 1) :
    (∃ E, E.IsCode ∧ f E = minOnCodes f) ∧
      ∀ E, E.IsCode → minOnCodes f ≤ f E := by
  obtain ⟨E, hE⟩ := ModCode.exists_isCode hn hodd
  have h : ∃ k, attained f k := ⟨_, E, hE, rfl⟩
  have hs := choose_spec (exists_min_nat _ h)
  rw [minOnCodes, dif_pos h]
  exact ⟨hs.1, fun B hB => Nat.le_of_not_gt fun hlt => hs.2 _ hlt ⟨B, hB, rfl⟩⟩

/-- Minimum missing-row count over self-dual codes containing the all-ones vector.
As for `minDeficit`, the value defaults to zero on an empty domain. -/
noncomputable def minMissing (m n : Nat) : Nat := minOnCodes (m := m) (n := n) ModCode.r

/-- Minimum odd-norm deficit. Its minimizing code may differ from one
attaining `minMissing`. -/
noncomputable def minDeficit (m n : Nat) : Nat := minOnCodes (m := m) (n := n) ModCode.d

theorem minMissing_spec (hn : n = 4*m) (hodd : m%2 = 1) :
    (∃ E : ModCode m n, E.IsCode ∧ E.r = minMissing m n) ∧
      ∀ E : ModCode m n, E.IsCode → minMissing m n ≤ E.r :=
  minOnCodes_spec _ hn hodd

theorem minDeficit_spec (hn : n = 4*m) (hodd : m%2 = 1) :
    (∃ E : ModCode m n, E.IsCode ∧ E.d = minDeficit m n) ∧
      ∀ E : ModCode m n, E.IsCode → minDeficit m n ≤ E.d :=
  minOnCodes_spec _ hn hodd

/-- A maximizing partial matrix fits into a single code after normalization.
Conversely every code gives a partial matrix with `n - r(E)` rows. -/
theorem missing_eq_minMissing (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2 = 1) :
    n - maxRows n = minMissing m n := by
  obtain ⟨⟨A, hA, he⟩, hmax⟩ := maxRows_spec (n := n) (by omega)
  obtain ⟨⟨E, hE, hmin⟩, hle⟩ := minMissing_spec hn hodd
  apply Nat.le_antisymm
  · rw [← hmin]
    exact Nat.sub_le_sub_left (hmax _ (hE.partial_rows hn hm hodd)) _
  · rw [← he]
    cases A with
    | nil =>
      have h := hle E hE
      unfold ModCode.r at h
      rw [List.length_nil, Nat.sub_zero]
      omega
    | cons a A =>
      obtain ⟨B, hB, _, _, hsize⟩ := hA.counted_after_normalizing hn hodd (a := a) (by simp)
      exact Nat.le_trans (hle B hB) (Nat.sub_le_sub_left hsize _)

/-- The lower estimate on the optimum uses a code minimizing `r`. -/
theorem optimum_lower (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2 = 1) :
    8 * minDeficit m n ≤ n - maxRows n := by
  obtain ⟨E, hE, he⟩ := (minMissing_spec hn hodd).1
  rw [missing_eq_minMissing hn hm hodd, ← he]
  exact Nat.le_trans (Nat.mul_le_mul_left _ ((minDeficit_spec hn hodd).2 E hE))
    (hE.lower_row_bound hn hm hodd)

end ExtremalCounts

namespace IsPartialHadamard

/-- Every extension of the prescribed rows obeys the same numerical bound. -/
theorem extension_bound (hL : IsPartialHadamard L) (hn : n = 4*m) (hm : 3 ≤ m)
    (hodd : m%2 = 1) (hone : ones n ∈ L) (hE : E.IsCode) (hle : rowSpan m L ≤ E) :
    8*E.d ≤ E.r ∧ E.r ≤ n - L.length :=
  ⟨hE.lower_row_bound hn hm hodd, hL.r_le_missing (by omega) hone hle⟩

theorem deficit_zero_of_seven (hL : IsPartialHadamard L) (hn : n = 4*m) (hm : 3 ≤ m)
    (hodd : m%2 = 1) (hone : ones n ∈ L) (hE : E.IsCode) (hle : rowSpan m L ≤ E)
    (hgap : n - L.length ≤ 7) : E.d = 0 := by
  obtain ⟨_, _⟩ := hL.extension_bound hn hm hodd hone hE hle
  omega

/-- Necessary and sufficient without any analytic hypothesis. -/
theorem completable_iff_exists_r_zero (hL : IsPartialHadamard L) (hn : n = 4*m)
    (hm : 3 ≤ m) (hodd : m%2 = 1) (hone : ones n ∈ L) :
    Completable L ↔ ∃ E : ModCode m n, E.IsCode ∧ rowSpan m L ≤ E ∧ E.r = 0 := by
  constructor
  · rintro ⟨R, hp, hlen⟩
    have hu : ones n ∈ L ++ R := List.mem_append.mpr (Or.inl hone)
    obtain ⟨E, hE, hle⟩ := hp.exists_extension hn hodd hu
    have h := hp.r_le_missing (by omega) hu hle
    exact ⟨E, hE, rowSpan_le (fun _ hx => hle
      (mem_rowSpan m (List.mem_append.mpr (Or.inl hx)))), by omega⟩
  · rintro ⟨E, hE, hle, hr⟩
    exact hL.completable_of_r_zero hn hm hodd hone hE hle hr

theorem exists_d_zero_of_completable (hL : IsPartialHadamard L) (hn : n = 4*m)
    (hm : 3 ≤ m) (hodd : m%2 = 1) (hone : ones n ∈ L) (hc : Completable L) :
    ∃ E : ModCode m n, E.IsCode ∧ rowSpan m L ≤ E ∧ E.d = 0 := by
  obtain ⟨E, hE, hle, hr⟩ := (hL.completable_iff_exists_r_zero hn hm hodd hone).mp hc
  have h := hE.lower_row_bound hn hm hodd
  exact ⟨E, hE, hle, by omega⟩

end IsPartialHadamard

end FJ.Combinatorics.PartialHadamards
