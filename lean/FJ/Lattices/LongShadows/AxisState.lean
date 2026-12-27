import FJ.Lattices.LongShadows.AxisBalance
import FJ.Lattices.LongShadows.AxisCoset

/-!
# Realizing projection steps with the original labels

A state consists of a current lattice, a balanced leading list and a map
from the original coefficient vectors. Its subgroup `J` records exactly
the labels removed so far. We record the effects of a step entirely
in terms of `J` and the sign on it.
-/
namespace FJ.Lattices.LongShadows.IntLattice.Axis

variable {m : Nat} {J K : IntVec m → Prop}

structure State (J : IntVec m → Prop) where
  n : Nat
  L : IntLattice n
  a : IntVec n
  b : IntVec n
  w : IntVec n
  r : Nat
  T : L.LeadingList a b w r
  A : AxisMap L J
  tracks : A.Tracks T
  ξ : SignChar n
  noUnit : L.NoUnitPart w
  balance : 2 * L.normNat w + L.loss b =
    3 * L.twistedDeficit ξ w + L.twistedDeficit ξ (addInt b w)

namespace State

variable (R : State J) {i : Fin m}

noncomputable abbrev sign := R.A.sign R.ξ
noncomputable abbrev loss := R.L.loss R.w
noncomputable abbrev deficit := R.L.twistedDeficit R.ξ R.w

def initial {n : Nat} {L : IntLattice n} {a b w : IntVec n}
    (T : L.LeadingList a b w m) (hno : L.NoUnitPart w) (ho : T.Orthonormal)
    (hB : L.loss b = L.loss w) {k : Nat} (hr : L.loss w = 2 * k) (hm : m = 3 * k) :
    State T.H :=
  ⟨n, L, a, b, w, m, T, T.initialMap ho, AxisMap.Tracks.initial T hno ho,
    SignChar.trivial n, hno, T.initial_balance hB hr hm⟩

/-- A sharp step counted on the original positions. -/
structure Step (i : Fin m) (S : State (labelJoin J i)) : Prop where
  length : S.r + (coset J i).length = R.r
  loss : S.loss = R.loss
  count : negatives J R.sign i = (coset J i).length / 2
  deficit : 2 * S.deficit + (coset J i).length + (coset J i).length % 2 = 2 * R.deficit
  extend : ∀ {x}, J x → S.sign x = R.sign x
  pivot : S.sign (unitInt i) = if (coset J i).length % 2 = 0 then 1 else -1

/-- A nonempty residual list always admits some eligible pivot. -/
theorem next (hE : EligiblePivot) (h : ¬∀ i, J (unitInt i)) :
    ∃ i, ¬J (unitInt i) ∧ J (smulInt 2 (unitInt i)) ∧ R.sign (smulInt 2 (unitInt i)) = 1 := by
  have hp := Nat.pos_of_ne_zero (fun hz => h (R.tracks.empty_iff.mp hz))
  obtain ⟨p, hd, hs⟩ := hE R.T R.ξ R.noUnit hp R.balance
  obtain ⟨i, hi, he⟩ := R.tracks.source p
  exact ⟨i, hi, (R.tracks.double_iff he).mp hd,
    (AxisMap.Tracks.double_sign he R.ξ hd).trans hs⟩

/-- Any eligible pivot gives a new realized state by following its winning branch. -/
theorem step (hC : TwoPartBound) (hi : ¬J (unitInt i))
    (hd : J (smulInt 2 (unitInt i))) (hs : R.sign (smulInt 2 (unitInt i)) = 1) :
    ∃ S : State (labelJoin J i), R.Step i S := by
  obtain ⟨p, he⟩ := R.tracks.locate i hi
  have hd' := (R.tracks.double_iff he).mpr hd
  have hs' := (AxisMap.Tracks.double_sign he R.ξ hd').symm.trans hs
  obtain ⟨P⟩ := R.T.project p R.ξ hd' hs' R.noUnit
  obtain ⟨hl, s, U, rem⟩ := R.T.remove_pivot p P hd'
  have hw := P.sharp hC R.noUnit R.balance
  let S : State (labelJoin J i) :=
    ⟨P.r, P.M, P.A, P.B, P.residual, s, U, R.A.after hi he P,
      R.tracks.after hi he P rem, P.winner, P.residual_noUnit, hw.balance⟩
  obtain ⟨hlen, hneg⟩ := R.tracks.counts hi he P rem
  refine ⟨S, ?_, P.residual_loss.trans hl, ?_, ?_, fun {_} hx => R.A.after_sign hi he P hx, ?_⟩
  · rw [← hlen]
    exact rem.length
  · rw [← hlen]
    exact hneg.symm.trans hw.count
  · rw [← hlen]
    change 2 * P.M.twistedDeficit P.winner P.residual + P.stepLength + P.stepLength % 2 =
      2 * R.L.twistedDeficit R.ξ R.w
    have := hw.R
    have := hw.count
    omega
  · rw [← hlen]
    exact R.A.after_pivot hi he P

/-- Complete a path as far as necessary for a specified generator to be
removed. The eventual sign kills its double, hence so did every earlier
sign whose domain already contained that double. -/
theorem double {J : IntVec m → Prop} (R : State J) (hC : TwoPartBound) (hE : EligiblePivot)
    (hd : J (smulInt 2 (unitInt i))) : R.sign (smulInt 2 (unitInt i)) = 1 := by
  by_cases hi : J (unitInt i)
  · exact R.A.sign_double R.ξ hi
  obtain ⟨j, hj, hjd, hjs⟩ := R.next hE (fun h => hi (h i))
  obtain ⟨S, hs⟩ := R.step hC hj hjd hjs
  have hlt : S.r < R.r := by
    have := hs.length
    have := coset_pos R.A.subgroup j
    omega
  rw [← hs.extend hd]
  exact double S hC hE (Or.inl hd)
termination_by R.r

/-- Accounting for one step with a prescribed sign at a specified
coset member. The member need not itself have been the pivot. -/
structure Advances (S : State K) (i : Fin m) (parity : Nat) (target : Int) : Prop where
  loss : S.loss = R.loss
  progress : 2 * S.deficit + R.r + parity = 2 * R.deficit + S.r
  extend : ∀ {x}, J x → S.sign x = R.sign x
  value : S.sign (unitInt i) = target

variable {R : State J}

theorem Step.advances {j : Fin m} {S : State (labelJoin J j)}
    (h : R.Step j S) {parity : Nat} (hp : (coset J j).length % 2 = parity)
    {target : Int} (ht : S.sign (unitInt i) = target) : R.Advances S i parity target := by
  refine ⟨h.loss, ?_, h.extend, ht⟩
  have := h.length
  have := h.deficit
  omega

end State
end FJ.Lattices.LongShadows.IntLattice.Axis
