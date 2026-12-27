import FJ.CodingTheory.BinaryShadows.RootExtensionReduction
import FJ.CodingTheory.BinaryShadows.Orthogonal

/-!
# Sharp rank bound for integral lattices with a full root frame

The determinant term counts dual cosets. The additive form keeps the
characteristic minimum visible and avoids truncated subtraction.
-/

namespace FJ.BinaryShadows

variable {n : Nat} {L : IntVec n → Prop}

/-- For an integral full root frame the defect of the binary code is
exactly the base-two logarithm of the lattice determinant. -/
theorem integral_root_frame_bound (hL : IntegralRootFrame L) :
    4 * reducedLatticeRank L + 3 * rootFrameLogDet L + 11 * rootFrameMinimum L ≤ 11 * n := by
  obtain ⟨x, hx, least⟩ := hL.selfOrthogonal.minimum
  have he := SelfOrthogonal.shadow_bound hL.selfOrthogonal hx least
  have hd : rootFrameLogDet L = defect (codeOf L) := hL.logDet_eq
  rw [hL.rank_eq, hd, hL.minimum_eq hx least]
  omega

/-- Equality is intrinsic to the reduced lattice. Its isometry to the
orthogonal sum can change the chosen root frame. -/
theorem integral_root_frame_eq (hL : IntegralRootFrame L) :
    4 * reducedLatticeRank L + 3 * rootFrameLogDet L + 11 * rootFrameMinimum L = 11 * n ↔
      ∃ k, LatticeEquiv (reducedLattice L) (GolayLatticeSum k) := by
  constructor
  · intro he
    obtain ⟨x, hx, least⟩ := hL.selfOrthogonal.minimum
    have hd : rootFrameLogDet L = defect (codeOf L) := hL.logDet_eq
    rw [hL.rank_eq, hd, hL.minimum_eq hx least] at he
    obtain ⟨k, hk⟩ := (SelfOrthogonal.shadow_eq hL.selfOrthogonal hx least).mp (by omega)
    exact ⟨k, latticeEquiv_trans hL.reduced_isometry (constructionA_equiv_of_code_equiv hk)⟩
  · rintro ⟨k, hk⟩
    obtain ⟨hu, hr, hs⟩ := hL.golay_invariants hk
    have hq : rootFrameLogDet L = 0 :=
      hL.logDet_eq.trans (hL.unimodular_iff.mp hu).defect_zero
    omega

/-- With the usual lower bound `s(L) ≥ n - 8k`, the determinant improves
the rank estimate by three quarters of its binary logarithm. -/
theorem integral_root_frame_long_bound {k : Nat} (hL : IntegralRootFrame L)
    (long : n ≤ rootFrameMinimum L + 8 * k) :
    4 * reducedLatticeRank L + 3 * rootFrameLogDet L ≤ 88 * k := by
  have := integral_root_frame_bound hL
  omega

theorem integral_root_frame_long_eq {k : Nat} (hL : IntegralRootFrame L)
    (long : n ≤ rootFrameMinimum L + 8 * k) :
    4 * reducedLatticeRank L + 3 * rootFrameLogDet L = 88 * k ↔
      LatticeEquiv (reducedLattice L) (GolayLatticeSum k) := by
  constructor
  · intro he
    have := integral_root_frame_bound hL
    obtain ⟨j, hj⟩ := (integral_root_frame_eq hL).mp (by omega)
    have hs := (hL.golay_invariants hj).2.2
    have e : j = k := by omega
    exact e ▸ hj
  · intro h
    obtain ⟨hu, hr, _⟩ := hL.golay_invariants h
    have hq : rootFrameLogDet L = 0 :=
      hL.logDet_eq.trans (hL.unimodular_iff.mp hu).defect_zero
    omega

/-- Corollary 6.1 applies without a unimodularity hypothesis, including its
original equality statement. -/
theorem integral_root_frame_long {k : Nat} (hL : IntegralRootFrame L)
    (long : ∀ y, RootCharacteristic L y → (2 * n : Int) ≤ dotInt y y + 16 * k) :
    reducedLatticeRank L ≤ 22 * k ∧
      (reducedLatticeRank L = 22 * k ↔ LatticeEquiv (reducedLattice L) (GolayLatticeSum k)) := by
  have hs := hL.long_iff.mp long
  have := integral_root_frame_long_bound hL hs
  refine ⟨by omega, fun h => (integral_root_frame_long_eq hL hs).mp (by omega), ?_⟩
  exact fun h => (hL.golay_invariants h).2.1

end FJ.BinaryShadows
