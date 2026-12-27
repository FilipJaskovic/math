import FJ.Combinatorics.PartialHadamards.SignsMinimum
import FJ.Lattices.LongShadows.RankAPI
import FJ.Lattices.LongShadows.SplitProperties

/-!
# The rank estimate in the coordinates of a fixed code

The lattice bounds are used at the actual rank `n = 4m`. Equality
determines the number of copies of the rank-23 model, including zero.
-/

namespace FJ.Combinatorics.PartialHadamards.ModCode.IsCode

open FJ.Lattices.LongShadows IntLattice

variable {m n : Nat} {E : ModCode m n}

theorem row_bounds_of_rank (H : RankBound) (hE : E.IsCode)
    (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2 = 1) :
    8 * E.d ≤ E.r ∧ E.r ≤ 23 * E.d := by
  obtain ⟨hl, hu⟩ := H (hE.lattice hn hm hodd)
  have he := hE.lattice_charMin_add hn hm hodd
  rw [hE.lattice_reducedRank hn hm hodd] at hl hu
  constructor
  · apply Rat.natCast_le_natCast.mp
    rw [Rat.natCast_mul]
    change 8 * (E.d : Rat) ≤ (E.r : Rat)
    grind
  · apply Rat.natCast_le_natCast.mp
    rw [Rat.natCast_mul]
    change (E.r : Rat) ≤ 23 * (E.d : Rat)
    grind

theorem row_eq_of_rank {O : IntLattice 23} (H : RankEquality O) (hE : E.IsCode)
    (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2 = 1) :
    E.r = 23 * E.d ↔ LatticeEquiv (hE.lattice hn hm hodd).reducedLattice (orthPow O E.d) := by
  constructor
  · intro h
    have hc := hE.lattice_charMin_add hn hm hodd
    have he := (H (hE.lattice hn hm hodd)).mp (by
      rw [hE.lattice_reducedRank hn hm hodd, h, Rat.natCast_mul]
      change 8 * (23 * (E.d : Rat)) = _
      grind)
    obtain ⟨k, hk⟩ := he
    have hr := hk.rank_eq
    rw [hE.lattice_reducedRank hn hm hodd] at hr
    rw [show E.d = k by omega]
    exact hk
  · intro h
    have hr := h.rank_eq
    rwa [hE.lattice_reducedRank hn hm hodd] at hr

end FJ.Combinatorics.PartialHadamards.ModCode.IsCode
