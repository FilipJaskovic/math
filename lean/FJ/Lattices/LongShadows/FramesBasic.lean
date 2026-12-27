import FJ.Lattices.LongShadows.LayerSpace

/-!
# Hamming coordinates for an equality partition

The seven positions are indexed by `Fin 7`. The point attached to a
position is its index plus one, read as three binary digits. The part
condition is stated in both directions, using one block at a time for
the construction of integral vectors.
-/

namespace FJ.Lattices.LongShadows.IntLattice

namespace Frames

variable {n k : Nat}

/-- The binary kernel of the three parity checks in a block. -/
def Hamming (s : Fin 7 → Bool) : Prop :=
  ∀ j : Fin 3, (sumFinInt fun g : Fin 7 =>
    if s g && (g.val + 1).testBit j.val then 1 else 0) % 2 = 0

def mask (v : Fin 7 → RatVec n) (s : Fin 7 → Bool) : RatVec n :=
  fun j => sumFinRat fun g => if s g then v g j else 0

def total (v : Fin k → RatVec n) : RatVec n :=
  fun j => sumFinRat fun i => v i j

/-- All projections occur, and every first-layer point projects to a listed axis. -/
structure Layer (L : IntLattice n) (a w : IntVec n)
    (v : Fin k → Fin 7 → RatVec n) : Prop where
  hit : ∀ i g, ∃ p, L.FirstLayer a w p ∧ L.projU w (ofInt p) = v i g
  cover : ∀ p, L.FirstLayer a w p → ∃ i g, L.projU w (ofInt p) = v i g

end Frames

open Frames

variable {n : Nat} (L : IntLattice n)

/-- Section 10, with the two sets of first-layer projections identified. -/
structure HammingFrame (a b w : IntVec n) (k : Nat) where
  v : Fin k → Fin 7 → RatVec n
  orth : ∀ i g j h, L.dotQ (v i g) (v j h) = if i = j ∧ g = h then 1 else 0
  double : ∀ i g, ∃ p, ofInt p = smulRat 2 (v i g)
  layerA : Layer L a w v
  layerB : Layer L b w v
  part : ∀ p, L.IsPart w p → ∃ s : Fin k → Fin 7 → Bool,
    (∀ i, Hamming (s i)) ∧ ofInt p = total (fun i => mask (v i) (s i))
  integral : ∀ i s, Hamming s → ∃ p, ofInt p = mask (v i) s

/-- Recovery is used for every new choice of the partition. -/
def HammingRecovery : Prop :=
  ∀ (a b w : IntVec n), L.ExternalFor a w → L.ExternalFor b w →
    L.dotI a b = 0 → L.IsShortest (addInt (addInt a b) w) → L.NoUnitPart w →
    L.loss a = L.loss w → L.loss b = L.loss w →
    ∀ {k : Nat}, L.loss w = 2 * k → L.normNat w = 7 * k → L.normNat b = 4 * k →
    Nonempty (L.HammingFrame a b w k)

end FJ.Lattices.LongShadows.IntLattice
