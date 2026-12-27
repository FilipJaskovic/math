import FJ.Lattices.LongShadows.AxisState

/-!
# Choosing either balanced sign

If a coset is not a singleton, the step at any one of its positions has
a negative member in the positive extension. Using that member as pivot
exchanges the two signs. Equality forces both negative counts to be the
same, hence the coset is even and both choices are attainable.
-/
namespace FJ.Lattices.LongShadows.IntLattice.Axis.State

variable {m : Nat} {J : IntVec m → Prop} (R : State J)
  (hC : TwoPartBound) (hE : EligiblePivot) {i : Fin m}
  (hi : ¬J (unitInt i)) (hd : J (smulInt 2 (unitInt i)))

include hC hE hi hd

/-- Singleton steps have negative sign and contribute one to the excess
of twice the deficit drop over the number of removed positions. -/
theorem single (hone : labelSingle J i) :
    ∃ S : State (labelJoin J i), R.Advances S i 1 (-1) := by
  obtain ⟨S, h⟩ := R.step hC hi hd (R.double hC hE hd)
  have hl := (coset_single R.A.subgroup i).mp hone
  refine ⟨S, h.advances (by rw [hl]) ?_⟩
  rw [h.pivot, hl]
  rfl

private theorem opposite (hmany : ¬labelSingle J i) :
    ∃ j ∈ coset J i, R.sign (subInt (unitInt j) (unitInt i)) = -1 ∧
      (coset J i).length % 2 = 0 := by
  obtain ⟨U, hu⟩ := R.step hC hi hd (R.double hC hE hd)
  have hl : 1 < (coset J i).length := by
    have := coset_pos R.A.subgroup i
    have := mt (coset_single R.A.subgroup i).mpr hmany
    omega
  have hn : 0 < negatives J R.sign i := by rw [hu.count]; omega
  obtain ⟨j, hj, hjn⟩ := some_negative hn
  have hf := fresh R.A.subgroup hi hj
  have h₂ := double_mem R.A.subgroup hd hj
  obtain ⟨V, hv⟩ := R.step hC hf h₂ (R.double hC hE h₂)
  have hsum := negatives_flip R.A R.ξ hj hjn
  change negatives J R.sign j + negatives J R.sign i = _ at hsum
  rw [hu.count, hv.count, coset_eq R.A.subgroup hj] at hsum
  exact ⟨j, hj, hjn, by omega⟩

/-- The initial labels of order two are distinct, since the initial
character is positive everywhere. -/
theorem distinct (hpos : ∀ x, R.sign x = 1) : labelSingle J i := by
  apply Classical.byContradiction
  intro hmany
  obtain ⟨_, _, hn, _⟩ := R.opposite hC hE hi hd hmany
  rw [hpos] at hn
  contradiction

/-- At every balanced step one can prescribe either sign on the named
position, by choosing a suitable pivot in its coset. -/
theorem balanced (hmany : ¬labelSingle J i) (b : Bool) :
    ∃ S : State (labelJoin J i), R.Advances S i 0 (if b then -1 else 1) := by
  obtain ⟨j, hj, hn, hp⟩ := R.opposite hC hE hi hd hmany
  cases b with
  | false =>
    obtain ⟨S, hs⟩ := R.step hC hi hd (R.double hC hE hd)
    exact ⟨S, hs.advances hp (by rw [hs.pivot, if_pos hp]; rfl)⟩
  | true =>
    have hj₀ := fresh R.A.subgroup hi hj
    have hd' := double_mem R.A.subgroup hd hj
    obtain ⟨S, hs⟩ := R.step hC hj₀ hd' (R.double hC hE hd')
    have hp' : (coset J j).length % 2 = 0 := by rw [coset_eq R.A.subgroup hj, hp]
    have hi' : labelJoin J j (unitInt i) := by
      rw [join_eq R.A.subgroup hj]
      exact labelJoin_pivot R.A.subgroup i
    have hsign := S.A.sign_sub S.ξ (labelJoin_pivot R.A.subgroup j) hi'
    change S.sign _ = S.sign _ * S.sign _ at hsign
    rw [hs.extend (mem_coset.mp hj), hn, hs.pivot, if_pos hp', Int.one_mul] at hsign
    rw [← join_eq R.A.subgroup hj]
    exact ⟨S, hs.advances hp' hsign.symm⟩

end FJ.Lattices.LongShadows.IntLattice.Axis.State
