import FJ.Lattices.LongShadows.PhaseKernel
import FJ.Lattices.LongShadows.Support
import FJ.Lattices.LongShadows.ProjectionAPI
import FJ.Lattices.LongShadows.Descent

/-!
# Support and the pivot alternative

A compatible phase bounds its support by the excess of the twisted
deficit over the ordinary loss. Without a pivot, this inequality
is strict at the critical ratio. In the untwisted case the same
estimate applies to every rational character of the label group.
-/
namespace FJ.Lattices.LongShadows.IntLattice.LeadingList

open Classical Phase

variable {n m k : Nat} {L : IntLattice n} {a b w : IntVec n}
    (T : L.LeadingList a b w m) (ξ : SignChar n)

theorem twist_on : SignOn T.H (fun x => ξ.val (T.lift x)) where
  group := T.H_subgroup
  pm := fun x => ξ.pm _
  add := by
    intro x y hx hy
    rw [T.lift_add hx hy, ξ.add]

/-- Support estimate for an arbitrary rational extension of the twisting signs. -/
theorem phase_support (p : IntVec m → Circle) (hp : Additive p)
    (ep : ∀ x, T.H x → p x = phaseOf (fun y => ξ.val (T.lift y)) x) :
    L.loss w + ((List.finRange m).filter fun i => decide (p (unitInt i) ≠ 0)).length ≤
      L.twistedDeficit ξ w := by
  apply T.support_of_cube_sum_ne_zero ξ
  exact cube_sum_ne_zero (T.twist_on ξ) p hp ep _ (fun _ => decide_eq_true_iff)

include T in
theorem base_deficit : L.loss w ≤ L.twistedDeficit ξ w := by
  obtain ⟨p, hp, ep⟩ := Phase.extend T.H_subgroup (T.twist_on ξ).phase
  exact Nat.le_trans (Nat.le_add_right _ _) (T.phase_support ξ p hp ep)

/-- Support of an untwisted character of the label group. -/
theorem labelSupportBound (hr : L.loss w = 2*k) : LabelSupportBound T.H k := by
  intro p hp ep
  have he (x : IntVec m) (hx : T.H x) :
      p x = phaseOf (fun y => (SignChar.trivial n).val (T.lift y)) x := by
    rw [ep _ hx]
    rfl
  have h := T.phase_support (SignChar.trivial n) p hp he
  rw [L.twistedDeficit_trivial T.hw] at h
  omega

/-- Absence of an eligible axis rules out balance, with no bound on
the orders of the images of the coordinate vectors. -/
theorem strict_deficit (hm : 0 < m)
    (hn : ∀ i, T.H (smulInt 2 (unitInt i)) → ξ.val (T.lift (smulInt 2 (unitInt i))) ≠ 1) :
    3 * L.loss w + 2 * m < 3 * L.twistedDeficit ξ w := by
  let f := phaseOf (fun y => ξ.val (T.lift y))
  have h2 (x) (_ : T.H x) : f x + f x = 0 := by
    unfold f phaseOf
    split <;> simp
  have he (i) (hi : T.H (smulInt 2 (unitInt i))) : f (smulInt 2 (unitInt i)) ≠ 0 := by
    unfold f phaseOf
    rw [if_neg (hn i hi)]
    exact Circle.half_ne_zero
  obtain ⟨p, hp, ep, hs⟩ := Phase.strict_support T.H_subgroup (T.twist_on ξ).phase h2 he hm
  have := T.phase_support ξ p hp ep
  omega

end FJ.Lattices.LongShadows.IntLattice.LeadingList
