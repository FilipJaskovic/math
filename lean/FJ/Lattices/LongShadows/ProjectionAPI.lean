import FJ.Lattices.LongShadows.FacesDefs
import FJ.Lattices.LongShadows.CyclesPath

/-!
# Sharp cases of the two-external-parts estimate

The projection process needs a pivot on every nonempty balanced list.
The bound at the empty list determines both final deficits.
-/
namespace FJ.Lattices.LongShadows.IntLattice

def TwoPartBound : Prop :=
  ∀ {n : Nat} (L : IntLattice n) (a b w : IntVec n) (ξ : SignChar n),
    L.IsShortest w → L.NoUnitPart w → L.ExternalFor a w → L.ExternalFor b w →
    L.dotI a b = 0 → L.IsShortest (addInt (addInt a b) w) →
    2 * L.normNat w + L.loss b ≤
      3 * L.twistedDeficit ξ w + L.twistedDeficit ξ (addInt b w)

def EligiblePivot : Prop :=
  ∀ {n m : Nat} {L : IntLattice n} {a b w : IntVec n}
    (T : L.LeadingList a b w m) (ξ : SignChar n),
    L.NoUnitPart w → 0 < m →
    2 * L.normNat w + L.loss b =
      3 * L.twistedDeficit ξ w + L.twistedDeficit ξ (addInt b w) →
    ∃ i : Fin m, T.H (smulInt 2 (unitInt i)) ∧ ξ.val (T.lift (smulInt 2 (unitInt i))) = 1

def TerminalBalance : Prop :=
  ∀ {n m : Nat} {L : IntLattice n} {a b w : IntVec n}
    (_ : L.LeadingList a b w m) (ξ : SignChar n),
    m = 0 → 2 * L.normNat w + L.loss b =
      3 * L.twistedDeficit ξ w + L.twistedDeficit ξ (addInt b w) →
    L.twistedDeficit ξ w = L.loss w ∧ L.twistedDeficit ξ (addInt b w) = L.loss b + L.loss w

end FJ.Lattices.LongShadows.IntLattice
