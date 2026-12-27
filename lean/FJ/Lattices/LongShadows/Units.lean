import FJ.Lattices.LongShadows.UnitsDrop
import FJ.Lattices.LongShadows.ProjectStep

/-!
# Projection followed by removal of all new unit parts

In §5 the projected characters have opposite values on each new unit.
If the two negative counts are `j` and `j'`, the guaranteed savings in
half the weighted deficit are `2j` and `1 + 2j'`. Their sum is one less
than twice the norm removed. In §8 equality also determines which branch
to follow and the exact change in each deficit.
-/

namespace FJ.Lattices.LongShadows.IntLattice.ProjectStep

variable {n : Nat} {L : IntLattice n} {a b w : IntVec n} {v : RatVec n}
    {ξ : SignChar n} (P : L.ProjectStep a b w v ξ)

/-- After the projection, subtract precisely the units active on the projected lift. -/
noncomputable def residual : IntVec P.r := P.M.dropUnits P.W

/-- Number of coordinates removed, including the pivot. -/
noncomputable def stepLength : Nat := (P.M.activeUnits P.W).length + 1

/-- Negative labels for the extension positive on the pivot. -/
noncomputable def stepNeg : Nat := unitNegCount P.χ₀ (P.M.activeUnits P.W)

/-- Negative labels among the new units for the extension negative on the pivot. -/
noncomputable def stepAlt : Nat := unitNegCount P.χ₁ (P.M.activeUnits P.W)

theorem projected_shortest : P.M.IsShortest P.W :=
  P.M.partition_sub_shortest_right P.ha.1 P.ha.2.1

theorem residual_shortest : P.M.IsShortest P.residual :=
  P.M.dropUnits_shortest P.projected_shortest

theorem residual_noUnit : P.M.NoUnitPart P.residual :=
  P.M.dropUnits_noUnit P.projected_shortest

theorem residual_ha : P.M.ExternalFor P.A P.residual :=
  P.ha.of_part (P.M.dropUnits_isPart P.projected_shortest)

theorem residual_hb : P.M.ExternalFor P.B P.residual :=
  P.hb.of_part (P.M.dropUnits_isPart P.projected_shortest)

theorem residual_hshort : P.M.IsShortest (addInt (addInt P.A P.B) P.residual) := by
  apply P.M.restrict_shortest P.hshort _ (P.M.dropUnits_isPart P.projected_shortest)
  rw [P.M.dotI_add_left, P.ha.2.1, P.hb.2.1]
  rfl

theorem residual_loss : P.M.loss P.residual = P.M.loss P.W :=
  P.M.dropUnits_loss P.projected_shortest

theorem residual_norm : P.M.normNat P.residual + P.stepLength = L.normNat w := by
  unfold residual stepLength
  rw [← Nat.add_assoc, P.M.dropUnits_norm P.projected_shortest, P.norm]

theorem residual_lt : P.M.normNat P.residual < L.normNat w := by
  have := P.residual_norm
  have hp : 0 < P.stepLength := Nat.succ_pos _
  omega

/-- The two pairs of inequalities after the full step, including the
changes from all new unit lines. -/
structure Branches : Prop where
  counts : P.stepNeg + P.stepAlt + 1 = P.stepLength
  R₀ : P.M.twistedDeficit P.χ₀ P.residual + P.stepNeg ≤ L.twistedDeficit ξ w
  B₀ : P.M.twistedDeficit P.χ₀ (addInt P.B P.residual) + P.stepNeg ≤
    L.twistedDeficit ξ (addInt b w)
  R₁ : P.M.twistedDeficit P.χ₁ P.residual + P.stepAlt + 1 ≤ L.twistedDeficit ξ w
  B₁ : P.M.twistedDeficit P.χ₁ (addInt P.B P.residual) + P.stepAlt ≤
    L.twistedDeficit ξ (addInt b w) + 1

theorem branches (hno : L.NoUnitPart w) : P.Branches := by
  have hcount := unitNegCount_flip P.χ₀ P.χ₁ (P.M.activeUnits P.W) (by
    intro t ht
    obtain ⟨hp, hu⟩ := P.M.mem_activeUnits.mp ht
    exact P.flip hno t hp hu)
  have hr := P.M.dropUnits_deficit P.projected_shortest
  have hb := P.M.dropUnits_deficit_add P.hb.1 P.hb.2.1
  constructor
  · exact congrArg (· + 1) hcount
  · simpa only [residual, stepNeg, hr] using P.R₀
  · simpa only [residual, stepNeg, hb] using P.B₀
  · simpa only [residual, stepAlt, hr] using P.R₁
  · simpa only [residual, stepAlt, hb] using P.B₁

/-- At least one choice of twist saves the entire norm removed. -/
theorem savings (hno : L.NoUnitPart w) :
    P.stepLength ≤ 2 * P.stepNeg ∨ P.stepLength ≤ 1 + 2 * P.stepAlt := by
  have := (P.branches hno).counts
  omega

/-- The induction step of Theorem C. Only the smaller class with its two
external parts and the two projected twists is used. -/
theorem theoremC (hno : L.NoUnitPart w)
    (ih : ∀ (u : IntVec P.r) (χ : SignChar P.r), P.M.normNat u < L.normNat w →
      P.M.IsShortest u → P.M.NoUnitPart u → P.M.ExternalFor P.A u →
      P.M.ExternalFor P.B u → P.M.dotI P.A P.B = 0 →
      P.M.IsShortest (addInt (addInt P.A P.B) u) →
      2 * P.M.normNat u + P.M.loss P.B ≤
        3 * P.M.twistedDeficit χ u + P.M.twistedDeficit χ (addInt P.B u)) :
    2 * L.normNat w + L.loss b ≤
      3 * L.twistedDeficit ξ w + L.twistedDeficit ξ (addInt b w) := by
  have hbound := fun χ => ih P.residual χ P.residual_lt P.residual_shortest
    P.residual_noUnit P.residual_ha P.residual_hb P.hab P.residual_hshort
  have := P.residual_norm
  have := P.loss_b
  obtain ⟨_, hR₀, hB₀, hR₁, hB₁⟩ := P.branches hno
  rcases P.savings hno with h | h
  · have := hbound P.χ₀
    omega
  · have := hbound P.χ₁
    omega

/-- Equality forces branch zero at even lengths and branch one at odd lengths. -/
noncomputable def winner : SignChar P.r :=
  if P.stepLength % 2 = 0 then P.χ₀ else P.χ₁

/-- Equation (8.3), keeping the possible increase of the second deficit
when the step has length one. -/
structure Winning : Prop where
  count : P.stepNeg = P.stepLength / 2
  balance : 2 * P.M.normNat P.residual + P.M.loss P.B =
    3 * P.M.twistedDeficit P.winner P.residual +
      P.M.twistedDeficit P.winner (addInt P.B P.residual)
  R : P.M.twistedDeficit P.winner P.residual + P.stepNeg + P.stepLength % 2 =
    L.twistedDeficit ξ w
  B : P.M.twistedDeficit P.winner (addInt P.B P.residual) + P.stepNeg =
    L.twistedDeficit ξ (addInt b w) + P.stepLength % 2

/-- Under equality, applying the bound to both residual twists determines
the negative count and makes the winning branch sharp in both deficits. -/
theorem winning (hno : L.NoUnitPart w)
    (hbal : 2 * L.normNat w + L.loss b =
      3 * L.twistedDeficit ξ w + L.twistedDeficit ξ (addInt b w))
    (ih : ∀ χ, 2 * P.M.normNat P.residual + P.M.loss P.B ≤
      3 * P.M.twistedDeficit χ P.residual + P.M.twistedDeficit χ (addInt P.B P.residual)) :
    P.Winning := by
  have := P.residual_norm
  have := P.loss_b
  have := ih P.χ₀
  have := ih P.χ₁
  obtain ⟨hcount, hR₀, hB₀, hR₁, hB₁⟩ := P.branches hno
  have h₀ : 2 * P.stepNeg ≤ P.stepLength := by omega
  have h₁ : 1 + 2 * P.stepAlt ≤ P.stepLength := by omega
  have hj : P.stepNeg = P.stepLength / 2 := by omega
  refine ⟨hj, ?_, ?_, ?_⟩ <;> unfold winner <;> split <;> omega

end FJ.Lattices.LongShadows.IntLattice.ProjectStep
