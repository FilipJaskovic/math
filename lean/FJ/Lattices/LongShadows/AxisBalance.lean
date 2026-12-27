import FJ.Lattices.LongShadows.AxisCleanup
import FJ.Lattices.LongShadows.Project
import FJ.Lattices.LongShadows.ProjectionAPI
import FJ.Lattices.LongShadows.Units

/-!
# Orthonormality of a leading list in the equality case

At each nonempty list, project an eligible index. Applying the two-part
bound after unit removal forces equality for the winning character.
The shorter list is therefore orthonormal by induction, and reinserting
the removed factors preserves orthonormality.
-/
namespace FJ.Lattices.LongShadows.IntLattice

variable {m n : Nat} {L : IntLattice n} {a b w : IntVec n}
  {v : RatVec n} {ξ : SignChar n}

theorem ProjectStep.sharp (P : L.ProjectStep a b w v ξ) (hC : TwoPartBound)
    (hno : L.NoUnitPart w) (hbal : 2 * L.normNat w + L.loss b =
      3 * L.twistedDeficit ξ w + L.twistedDeficit ξ (addInt b w)) :
    P.Winning :=
  P.winning hno hbal (fun χ =>
    hC P.M P.A P.B P.residual χ P.residual_shortest P.residual_noUnit
      P.residual_ha P.residual_hb P.hab P.residual_hshort)

namespace LeadingList

variable (T : L.LeadingList a b w m)

theorem orthonormal_balance (hC : TwoPartBound) (hE : EligiblePivot)
    (ξ : SignChar n) (hno : L.NoUnitPart w)
    (hbal : 2 * L.normNat w + L.loss b =
      3 * L.twistedDeficit ξ w + L.twistedDeficit ξ (addInt b w)) :
    T.Orthonormal := by
  induction m using Nat.strongRecOn generalizing n with
  | ind m ih =>
    by_cases hz : m = 0
    · intro i
      have := i.isLt
      omega
    obtain ⟨i, hi, hξ⟩ := hE T ξ hno (by omega) hbal
    obtain ⟨P⟩ := T.project i ξ hi hξ hno
    obtain ⟨_, s, S, rem⟩ := T.remove_pivot i P hi
    have hs : s < m := by have := rem.length; omega
    exact rem.lift (ih s hs S P.winner P.residual_noUnit (P.sharp hC hno hbal).balance)

include T in
theorem initial_deficit {k : Nat} (hr : L.loss w = 2 * k) :
    L.twistedDeficit (SignChar.trivial n) w = 4 * k := by
  have := (L.sigma_parity T.hw).2
  change L.normNat w - L.sigma w = _
  omega

include T in
theorem initial_balance (hB : L.loss b = L.loss w)
    {k : Nat} (hr : L.loss w = 2 * k) (hm : m = 3 * k) :
    2 * L.normNat w + L.loss b =
      3 * L.twistedDeficit (SignChar.trivial n) w +
        L.twistedDeficit (SignChar.trivial n) (addInt b w) := by
  have := (L.sigma_parity T.hw).2
  have := (L.sigma_parity T.hb.1).2
  have := T.hb.2.2
  have := T.length_eq
  rw [T.initial_deficit hr]
  change _ = _ + (L.normNat (addInt b w) - L.sigma (addInt b w))
  omega

/-- The orthonormality assertion of Proposition 8.1. -/
theorem orthonormal_of (hC : TwoPartBound) (hE : EligiblePivot)
    (hno : L.NoUnitPart w) (_hA : L.loss a = L.loss w) (hB : L.loss b = L.loss w)
    {k : Nat} (hr : L.loss w = 2 * k) (hm : m = 3 * k) :
    ∀ i j, L.dotQ (T.f i) (T.f j) = if i = j then 1 else 0 :=
  T.orthonormal_balance hC hE _ hno (T.initial_balance hB hr hm)

end LeadingList
end FJ.Lattices.LongShadows.IntLattice
