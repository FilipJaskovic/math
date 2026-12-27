import FJ.Lattices.LongShadows.Rank
import FJ.Lattices.LongShadows.Model
import FJ.Lattices.LongShadows.ModelCertificate
import FJ.Lattices.LongShadows.ModularOmega

/-!
# Integral lattices with long shadows

The main declarations are `rank_bound`, `rank_eq`, `theoremB` and
`theoremC_add`. The finite inequality `theoremB_ineq` and the forward
classification `split_of_sharp` have no analytic hypotheses.
-/
namespace FJ.Lattices.LongShadows.IntLattice

/-- The maximum reduced rank at characteristic minimum at least n − 8k.
The first conjunct gives the bound and its equality cases. The second
gives a unimodular witness at every k, including k = 0. -/
theorem maximum_reduced_rank (θ : ThetaBound) (k : Nat) :
    (∀ {n : Nat} (L : IntLattice n), (n : Rat) - 8 * k ≤ L.charMin →
      L.reducedRank ≤ 23*k ∧
        (L.reducedRank = 23*k ↔ LatticeEquiv L.reducedLattice (orthPow O23 k))) ∧
    (orthPow O23 k).IsUnimodular ∧ (orthPow O23 k).reducedRank = 23*k ∧
      (orthPow O23 k).charMin = ((23*k : Nat) : Rat) - 8 * k := by
  refine ⟨?_, O23_unimodular.orthPow k, reducedRank_eq_of_no_units
    (no_units_orthPow O23_no_units k), ?_⟩
  · intro n L hs
    have hu := (rank_bound θ L).2
    constructor
    · apply Rat.natCast_le_natCast.mp
      rw [Rat.natCast_mul]
      change (L.reducedRank : Rat) ≤ 23 * (k : Rat)
      grind
    · refine ⟨fun h => ?_, fun e => e.rank_eq⟩
      have hq : (L.reducedRank : Rat) = 23 * (k : Rat) := by rw [h, Rat.natCast_mul]; rfl
      obtain ⟨j, hej⟩ := (rank_eq θ L).mp (by grind)
      have := hej.rank_eq
      rw [show k = j by omega]
      exact hej
  · rw [O23_pow_charMin, Rat.natCast_mul]
    grind

end FJ.Lattices.LongShadows.IntLattice
