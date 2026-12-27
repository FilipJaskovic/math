import FJ.Lattices.LongShadows.Lattice

/-!
# Generation by short vectors

A lattice is generated through a threshold if every subgroup containing
all vectors of norm at most that threshold contains the whole lattice.
-/

namespace FJ.Lattices.LongShadows.IntLattice

def GeneratedUpTo {n : Nat} (L : IntLattice n) (D : Nat) : Prop :=
  ∀ S : IntVec n → Prop, IsIntSubgroup S → (∀ v, L.normNat v ≤ D → S v) → ∀ v, S v

end FJ.Lattices.LongShadows.IntLattice
