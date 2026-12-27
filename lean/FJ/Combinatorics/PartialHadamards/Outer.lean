import FJ.Combinatorics.PartialHadamards.OuterDeficit
import FJ.Combinatorics.PartialHadamards.OuterMoves

/-!
# Orthogonal outer products

For a design `D` with local codes `B` and fixed column signs `δ`, the
construction is `D.code δ B`. Under `D.Valid δ B`, the conclusions of
the direct sum lemma are `recognize`, `row_iff`, `t_eq`, `r_eq`, `d_eq`
and `index_eq` in the namespace `OuterDesign.Valid`. Its `move`, `gain`
and `positiveMove` transport one local replacement.
-/
