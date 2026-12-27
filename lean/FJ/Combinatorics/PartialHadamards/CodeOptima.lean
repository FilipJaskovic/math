import FJ.Combinatorics.PartialHadamards.CodeOptimaBasic
import FJ.Combinatorics.PartialHadamards.SignsBound
import FJ.Lattices.LongShadows.Rank

/-!
Comparison of the two optima and completion of prescribed rows.
Only the upper estimate for a fixed code uses the analytic input.
-/

namespace FJ.Combinatorics.PartialHadamards

open FJ.Lattices.LongShadows

variable {m n : Nat} {L : List (IntVec n)} {E : ModCode m n}

/-- Corollary A.1 for the unrestricted problem. For the upper estimate choose
a code minimizing the deficit. The lower estimate used one minimizing `r`. -/
theorem optimum_bounds (θ : IntLattice.ThetaBound)
    (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2 = 1) :
    8 * minDeficit m n ≤ n - maxRows n ∧ n - maxRows n ≤ 23 * minDeficit m n := by
  refine ⟨optimum_lower hn hm hodd, ?_⟩
  obtain ⟨E, hE, hd⟩ := (minDeficit_spec hn hodd).1
  rw [missing_eq_minMissing hn hm hodd, ← hd]
  exact Nat.le_trans ((minMissing_spec hn hodd).2 E hE)
    (ModCode.IsCode.row_bounds_of_rank (IntLattice.rank_bound θ) hE hn hm hodd).2

/-- All lines are present in a fixed code exactly at deficit zero. -/
theorem ModCode.IsCode.complete_iff_d_zero (θ : IntLattice.ThetaBound)
    (hE : E.IsCode) (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2 = 1) :
    E.t = n ↔ E.d = 0 := by
  obtain ⟨_, _⟩ := ModCode.IsCode.row_bounds_of_rank (IntLattice.rank_bound θ) hE hn hm hodd
  have := hE.t_add_r hn hm hodd
  omega

/-- The extension is required to contain the prescribed row module. -/
theorem IsPartialHadamard.completable_iff_exists_d_zero (θ : IntLattice.ThetaBound)
    (hL : IsPartialHadamard L) (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2 = 1)
    (hone : ones n ∈ L) :
    Completable L ↔ ∃ E : ModCode m n, E.IsCode ∧ rowSpan m L ≤ E ∧ E.d = 0 := by
  refine ⟨hL.exists_d_zero_of_completable hn hm hodd hone, ?_⟩
  rintro ⟨E, hE, hle, hd⟩
  have h := (ModCode.IsCode.row_bounds_of_rank (IntLattice.rank_bound θ) hE hn hm hodd).2
  exact hL.completable_of_r_zero hn hm hodd hone hE hle (by omega)

/-- Column normalization does not change whether a matrix can be completed.
The code test is applied to the normalized rows. -/
theorem IsPartialHadamard.completable_iff_after_normalizing (θ : IntLattice.ThetaBound)
    (hL : IsPartialHadamard L) (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2 = 1)
    {a : IntVec n} (ha : a ∈ L) :
    Completable L ↔ ∃ E : ModCode m n, E.IsCode ∧
      rowSpan m (L.map (flipColumns a)) ≤ E ∧ E.d = 0 := by
  have hs := hL.sign a ha
  rw [← completable_map_iff hs]
  exact IsPartialHadamard.completable_iff_exists_d_zero θ
    (hL.map_flipColumns hs) hn hm hodd (hL.ones_mem_map ha)

end FJ.Combinatorics.PartialHadamards
