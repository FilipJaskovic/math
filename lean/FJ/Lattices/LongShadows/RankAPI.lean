import FJ.Lattices.LongShadows.Lattice

/-!
# The analytic input and the rank estimate

`ThetaBound` is precisely the lower bound and congruence of Proposition 6.1.
It is an explicit hypothesis, restricted to characteristic vectors of
unimodular lattices. The input is unnecessary for the finite inequality.
-/
namespace FJ.Lattices.LongShadows.IntLattice

def ThetaBound : Prop :=
  ∀ {n : Nat} (L : IntLattice n), L.IsUnimodular → ∀ w : IntVec n,
    L.IsCharCovector (ofInt w) → L.IsShortest w →
      L.normNat w % 8 = n % 8 ∧ 3 * L.normNat w ≤ n + 2 * L.sigma w

/-- The rank estimate, including the elementary lower inequality. -/
def RankBound : Prop :=
  ∀ {n : Nat} (L : IntLattice n),
    (n : Rat) - L.charMin ≤ (L.reducedRank : Rat) ∧
    8 * (L.reducedRank : Rat) ≤ 23 * ((n : Rat) - L.charMin)

/-- An isometry description of every case of equality, for a specified model. -/
def RankEquality (O : IntLattice 23) : Prop :=
  ∀ {n : Nat} (L : IntLattice n),
    8 * (L.reducedRank : Rat) = 23 * ((n : Rat) - L.charMin) ↔
      ∃ k : Nat, LatticeEquiv L.reducedLattice (orthPow O k)

end FJ.Lattices.LongShadows.IntLattice
