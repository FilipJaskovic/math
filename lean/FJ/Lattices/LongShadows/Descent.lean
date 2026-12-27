import FJ.Lattices.LongShadows.DescentMinimum
import FJ.Lattices.LongShadows.DescentInterpolation
import FJ.Lattices.LongShadows.DescentComparison

/-!
# Section 2. Two descents and the bound of Theorem B

Two successive minimal parts give the joint orthogonal partition needed
for Theorem C. Its specialization to the trivial character supplies the
third norm bound, with all three bounds tight in the equality case.
-/

namespace FJ.Lattices.LongShadows.IntLattice

variable {n : Nat} (L : IntLattice n)

/-- Multiple external parts must belong to a single orthogonal partition,
as required by the convention in Section 1. -/
def TheoremCStatement : Prop :=
  ∀ {n : Nat} (L : IntLattice n) (a b w : IntVec n) (ξ : SignChar n),
    L.IsShortest w →
    L.NoUnitPart w →
    L.ExternalFor a w →
    L.ExternalFor b w →
    L.dotI a b = 0 →
    L.IsShortest (addInt (addInt a b) w) →
    2 * L.normNat w ≤ 3 * L.twistedDeficit ξ w + L.twistedDeficit ξ (addInt b w) - L.loss b

/-- The subtracted loss is always covered by the second twisted deficit,
including for the zero remainder. -/
theorem TheoremCStatement.ineq (hC : TheoremCStatement) {a b w : IntVec n}
    (ξ : SignChar n) (hw : L.IsShortest w) (hno : L.NoUnitPart w)
    (ha : L.ExternalFor a w) (hb : L.ExternalFor b w)
    (hab : L.dotI a b = 0) (hs : L.IsShortest (addInt (addInt a b) w)) :
    2 * L.normNat w + L.loss b ≤
      3 * L.twistedDeficit ξ w + L.twistedDeficit ξ (addInt b w) := by
  have := (L.thm_interpolate hb.1 hb.2.1 ξ).2.2
  have := hC L a b w ξ hw hno ha hb hab hs
  omega

theorem twistedDeficit_trivial {w : IntVec n} (hw : L.IsShortest w) :
    L.twistedDeficit (SignChar.trivial n) w = 2 * L.loss w := by
  have := (L.sigma_parity hw).2
  change L.normNat w - L.sigma w = _
  omega

/-- The norm bound on the remainder after two descents. -/
theorem TheoremCStatement.trivial (hC : TheoremCStatement) {a b w : IntVec n}
    (hw : L.IsShortest w) (hno : L.NoUnitPart w)
    (ha : L.ExternalFor a w) (hb : L.ExternalFor b w)
    (hab : L.dotI a b = 0) (hs : L.IsShortest (addInt (addInt a b) w)) :
    2 * L.normNat w ≤ 6 * L.loss w + L.loss b := by
  have h := hC.ineq L (SignChar.trivial n) hw hno ha hb hab hs
  rw [L.twistedDeficit_trivial hw, L.twistedDeficit_trivial hb.1, hb.2.2] at h
  omega

/-- Testing for unit parts at one shortest lift suffices for the entire class.
On a unit the scalar product is bounded in absolute value by one, and its
parity is constant throughout the class. -/
theorem NoUnitPart.of_mem_shortestLifts {w v : IntVec n}
    (hw : L.IsShortest w) (hno : L.NoUnitPart w) (hv : v ∈ L.shortestLifts w) :
    L.NoUnitPart v := by
  intro p hp hunit
  obtain ⟨q, hq⟩ := (L.mem_shortestLifts.mp hv).1
  unfold IsPart at hp
  rw [hq, L.dotI_sub_left, L.dotI_smul_left] at hp
  have hpos := (L.isShortest_iff_parts w).mp hw p
  have hneg := (L.isShortest_iff_parts w).mp hw (negInt p)
  rw [L.dotI_neg_right, L.normI_neg] at hneg
  have hne : ¬ L.IsPart w p := fun hp => hno p hp hunit
  apply hno (negInt p) _ (by rw [L.normI_neg, hunit])
  unfold IsPart at hne ⊢
  rw [L.dotI_neg_right, L.normI_neg]
  omega

/-- Refining the second part keeps its pieces perpendicular to the first. -/
theorem partition_orth_of_part {a b p : IntVec n}
    (hs : L.IsShortest (addInt a b)) (hab : L.dotI a b = 0) (hp : L.IsPart b p) :
    L.dotI a p = 0 := by
  have hflip : subInt b (smulInt 2 p) ∈ L.shortestLifts b :=
    L.mem_shortestLifts.mpr ⟨⟨p, rfl⟩, L.part_to_lift_iff.mp hp⟩
  have h := (L.partition_sub_orth hs hab (L.self_mem_shortestLifts a) hflip).1
  rw [L.dotI_sub_right, hab, L.dotI_smul_right] at h
  omega

/-- Any unit in the second part also occurs in the full partition. -/
theorem NoUnitPart.of_partition {a b : IntVec n}
    (hs : L.IsShortest (addInt a b)) (hab : L.dotI a b = 0)
    (hno : L.NoUnitPart (addInt a b)) : L.NoUnitPart b := by
  intro p hp
  apply hno p
  unfold IsPart
  rw [L.dotI_add_left, L.partition_orth_of_part hs hab hp, Int.zero_add]
  exact hp

/-- Two successive minimal parts. The second descent may change the
representative of the first complement. Substituting it gives the single
shortest lift required by Theorem C. -/
theorem two_descents {W : IntVec n} (hW : L.IsShortest W) (hno : L.NoUnitPart W) :
    ∃ a b w : IntVec n,
      addInt (addInt a b) w ∈ L.shortestLifts W ∧
      L.dotI a b = 0 ∧ L.IsShortest (addInt (addInt a b) w) ∧
      L.IsShortest w ∧ L.NoUnitPart w ∧ L.ExternalFor a w ∧ L.ExternalFor b w ∧
      L.loss a = L.loss W ∧ L.loss b ≤ L.loss W ∧ L.loss w ≤ L.loss b ∧
      L.normNat W = L.normNat a + L.normNat b + L.normNat w ∧
      L.normNat a + L.loss b ≤ 3 * L.loss W ∧
      L.normNat b + L.loss w ≤ 3 * L.loss b := by
  obtain ⟨W', hW', a, ha, hra, _, hda⟩ := L.exists_min_loss_part hW
  let e := subInt W' a
  have hae : L.dotI a e = 0 := (L.isPart_iff_orth W' a).mp ha
  have hWa : addInt a e = W' := by funext i; simp [e, addInt, subInt]; omega
  have hsae : L.IsShortest (addInt a e) := by
    rw [hWa]
    exact IsShortest.of_sameMod2_eq_norm L hW (L.mem_shortestLifts.mp hW').1
      (L.mem_shortestLifts.mp hW').2
  have he := L.partition_sub_shortest_right hsae hae
  obtain ⟨e', he', b, hb, hrb, _, hdb⟩ := L.exists_min_loss_part he
  let w := subInt e' b
  have hbw : L.dotI b w = 0 := (L.isPart_iff_orth e' b).mp hb
  have heb : addInt b w = e' := by funext i; simp [w, addInt, subInt]; omega
  have hsbw : L.IsShortest (addInt b w) := by
    rw [heb]
    exact IsShortest.of_sameMod2_eq_norm L he (L.mem_shortestLifts.mp he').1
      (L.mem_shortestLifts.mp he').2
  have hw := L.partition_sub_shortest_right hsbw hbw

  -- Substitute the new complement before refining the partition.
  obtain ⟨hae', hsub⟩ := L.partition_sub_orth hsae hae (L.self_mem_shortestLifts a) he'
  have hmem : addInt a e' ∈ L.shortestLifts W := by
    rw [hWa] at hsub
    obtain ⟨hm₁, hn₁⟩ := L.mem_shortestLifts.mp hW'
    obtain ⟨hm₂, hn₂⟩ := L.mem_shortestLifts.mp hsub
    exact L.mem_shortestLifts.mpr ⟨hm₁.trans hm₂, hn₂.trans hn₁⟩
  have hs := IsShortest.of_sameMod2_eq_norm L hW (L.mem_shortestLifts.mp hmem).1
    (L.mem_shortestLifts.mp hmem).2
  have hab := L.partition_orth_of_part hs hae' hb
  have haw := L.partition_orth_of_part hs hae' (L.isPart_complement hb)
  have hall : addInt (addInt a b) w = addInt a e' := by
    rw [← heb]; funext i; simp [addInt]; omega
  have hnow : L.NoUnitPart w := by
    have hu := NoUnitPart.of_mem_shortestLifts L hW hno hmem
    have hu' := NoUnitPart.of_partition L hs hae' hu
    exact NoUnitPart.of_partition L hsbw hbw (heb ▸ hu')

  -- Monotonicity sandwiches the loss on a+w between the two equal values.
  have hexta : L.ExternalFor a w := by
    have hsplit : addInt (addInt a w) b = addInt a e' := by
      rw [← heb]; funext i; simp [addInt]; omega
    have horth : L.dotI (addInt a w) b = 0 := by
      rw [L.dotI_add_left, hab, L.dotI_comm w b, hbw, Int.zero_add]
    have hs' : L.IsShortest (addInt (addInt a w) b) := hsplit ▸ hs
    have hsaw := L.partition_sub_shortest_left hs' horth
    have hupper := L.loss_mono hs' horth
    rw [hsplit, L.loss_eq_of_mem_shortestLifts hW hmem, ← hra] at hupper
    exact ⟨hsaw, haw, Nat.le_antisymm hupper (L.loss_mono hsaw haw)⟩
  have hextb : L.ExternalFor b w := by
    refine ⟨hsbw, hbw, ?_⟩
    rw [heb, L.loss_eq_of_mem_shortestLifts he he', hrb]
  have hr₁ : L.loss b ≤ L.loss W := by
    have hcomm : addInt e a = addInt a e := by funext i; simp [addInt]; omega
    have h := L.loss_mono (hcomm ▸ hsae) (L.dotI_comm a e ▸ hae)
    rw [hcomm, hWa, L.loss_eq_of_mem_shortestLifts hW hW'] at h
    exact hrb ▸ h
  have hr : L.loss w ≤ L.loss b := by
    have hcomm : addInt w b = addInt b w := by funext i; simp [addInt]; omega
    have h := L.loss_mono (hcomm ▸ hsbw) (L.dotI_comm b w ▸ hbw)
    rw [hcomm, hextb.2.2] at h
    exact h
  have hnorm : L.normNat W = L.normNat a + L.normNat b + L.normNat w := by
    have h := (L.mem_shortestLifts.mp hmem).2
    rw [L.normI_add, hae', ← heb, L.normI_add, hbw] at h
    have := L.normNat_cast a
    have := L.normNat_cast b
    have := L.normNat_cast w
    have := L.normNat_cast W
    omega
  refine ⟨a, b, w, hall ▸ hmem, hab, hall ▸ hs, hw, hnow, hexta, hextb, hra, hr₁, hr, hnorm, ?_, ?_⟩
  · rw [hrb]; exact hda
  · rw [hrb]; exact hdb

/-- The loss formulation of Theorem B. -/
theorem theoremB_loss_of_theoremC (hC : TheoremCStatement) {W : IntVec n}
    (hW : L.IsShortest W) (hno : L.NoUnitPart W) :
    2 * L.normNat W ≤ 15 * L.loss W := by
  obtain ⟨a, b, w, _, hab, hs, hw, hn, ha, hb, _, hr₁, hr, hnorm, hda, hdb⟩ :=
    L.two_descents hW hno
  have := hC.trivial L hw hn ha hb hab hs
  omega

/-- The signed moment bound in Theorem B. -/
theorem theoremB_ineq_of_theoremC (hC : TheoremCStatement) {W : IntVec n}
    (hW : L.IsShortest W) (hno : L.NoUnitPart W) :
    15 * L.sigma W ≤ 11 * L.normNat W := by
  have := L.theoremB_loss_of_theoremC hC hW hno
  have := (L.sigma_parity hW).2
  omega

/-- The equality setup for Section 8. Both descents and the final bound
must be tight, and the common loss must be even. -/
theorem equality_setup_of_sharp (hC : TheoremCStatement) {W : IntVec n}
    (hW : L.IsShortest W) (hno : L.NoUnitPart W) (heq : 15 * L.sigma W = 11 * L.normNat W) :
    ∃ (k : Nat) (a b w : IntVec n),
      addInt (addInt a b) w ∈ L.shortestLifts W ∧
      L.dotI a b = 0 ∧ L.dotI a w = 0 ∧ L.dotI b w = 0 ∧
      L.IsShortest w ∧ L.NoUnitPart w ∧
      L.ExternalFor a w ∧ L.ExternalFor b w ∧
      L.normNat a = 4 * k ∧ L.normNat b = 4 * k ∧ L.normNat w = 7 * k ∧
      L.loss W = 2 * k ∧ L.loss a = 2 * k ∧ L.loss b = 2 * k ∧ L.loss w = 2 * k := by
  obtain ⟨a, b, w, hmem, hab, hs, hw, hn, ha, hb, hra, hr₁, hr, hnorm, hda, hdb⟩ :=
    L.two_descents hW hno
  have := hC.trivial L hw hn ha hb hab hs
  have := (L.sigma_parity hW).2
  refine ⟨L.loss W / 2, a, b, w, hmem, hab, ha.2.1, hb.2.1, hw, hn, ha, hb, ?_⟩
  repeat' constructor
  all_goals omega

end FJ.Lattices.LongShadows.IntLattice
