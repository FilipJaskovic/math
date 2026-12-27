import FJ.Combinatorics.PartialHadamards.SignsBound

/-!
# The seven-row consequence of the rank bound

The lower bound first forces the deficit to vanish. The upper bound
then eliminates the entire reduced lattice. This argument uses the
rank theorem, so it inherits its analytic input.
-/

namespace FJ.Combinatorics.PartialHadamards.ModCode.IsCode

open FJ.Lattices.LongShadows

variable {m n : Nat} {E : ModCode m n}

theorem r_eq_zero_of_le_seven (H : IntLattice.RankBound) (hE : E.IsCode)
    (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2 = 1) (hr : E.r ≤ 7) : E.r = 0 := by
  obtain ⟨hl, hu⟩ := hE.row_bounds_of_rank H hn hm hodd
  omega

end FJ.Combinatorics.PartialHadamards.ModCode.IsCode
