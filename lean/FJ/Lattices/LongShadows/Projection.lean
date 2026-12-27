import FJ.Lattices.LongShadows.Phase
import FJ.Lattices.LongShadows.Project
import FJ.Lattices.LongShadows.Faces
import FJ.Lattices.LongShadows.Units

/-!
# The two-part bound and the order theorem

The moment estimates force strict slack unless there is an axis to
project away. After projection both sign branches have smaller norm.
The same strict alternative supplies the pivot in every balanced state.
-/
namespace FJ.Lattices.LongShadows.IntLattice

open Classical
variable {n m : Nat} {L : IntLattice n} {a b w : IntVec n}

theorem LeadingList.pivot_of_le (T : L.LeadingList a b w m) (ξ : SignChar n)
    (hm : 0 < m)
    (hle : 3 * L.twistedDeficit ξ w + L.twistedDeficit ξ (addInt b w) ≤
      2 * L.normNat w + L.loss b) :
    ∃ i : Fin m, T.H (smulInt 2 (unitInt i)) ∧ ξ.val (T.lift (smulInt 2 (unitInt i))) = 1 := by
  apply Classical.byContradiction
  intro hn
  have := T.strict_deficit ξ hm (fun i hi he => hn ⟨i, hi, he⟩)
  have := (L.thm_interpolate T.hb.1 T.hb.2.1 ξ).2.2
  have := (L.sigma_parity T.hw).2
  have := T.length_eq
  omega

theorem eligiblePivot : EligiblePivot := by
  intro n m L a b w T ξ _ hm he
  exact T.pivot_of_le ξ hm (Nat.le_of_eq he.symm)

theorem terminalBalance : TerminalBalance := by
  intro n m L a b w T ξ hm he
  have := T.base_deficit ξ
  have := (L.thm_interpolate T.hb.1 T.hb.2.1 ξ).2.2
  have := (L.sigma_parity T.hw).2
  have := T.length_eq
  omega

/-- Theorem C, in a form that does not truncate subtraction. -/
theorem theoremC_add : TwoPartBound := by
  intro n L a b w ξ hw hno ha hb hab hs
  generalize he : L.normNat w = d
  induction d using Nat.strongRecOn generalizing n with
  | ind d ih =>
    obtain ⟨T⟩ := L.exists_leadingList ha hb hab hs
    by_cases hz : L.sigma w = 0
    · have := T.base_deficit ξ
      have := (L.thm_interpolate hb.1 hb.2.1 ξ).2.2
      have := (L.sigma_parity hw).2
      omega
    by_cases hlt : 2 * d + L.loss b < 3 * L.twistedDeficit ξ w + L.twistedDeficit ξ (addInt b w)
    · exact Nat.le_of_lt hlt
    obtain ⟨i, hi, hi'⟩ := T.pivot_of_le ξ (by omega) (by omega)
    obtain ⟨P⟩ := T.project i ξ hi hi' hno
    rw [← he]
    apply P.theoremC hno
    intro u χ hu hus hun hua hub hab' hs'
    exact ih _ (Nat.lt_of_lt_of_eq hu he) P.M P.A P.B u χ hus hun hua hub hab' hs' rfl

theorem theoremC : TheoremCStatement := by
  intro n L a b w ξ hw hno ha hb hab hs
  have := theoremC_add L a b w ξ hw hno ha hb hab hs
  omega

/-- Loss for any shortest class without unit parts. -/
theorem theoremB_loss (L : IntLattice n) {w : IntVec n}
    (hw : L.IsShortest w) (hno : L.NoUnitPart w) :
    2 * L.normNat w ≤ 15 * L.loss w :=
  L.theoremB_loss_of_theoremC theoremC hw hno

/-- The sharp finite order inequality of Theorem B. -/
theorem theoremB_ineq (L : IntLattice n) {w : IntVec n}
    (hw : L.IsShortest w) (hno : L.NoUnitPart w) :
    15 * L.sigma w ≤ 11 * L.normNat w :=
  L.theoremB_ineq_of_theoremC theoremC hw hno

end FJ.Lattices.LongShadows.IntLattice
