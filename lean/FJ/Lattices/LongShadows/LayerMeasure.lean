import FJ.Lattices.LongShadows.LayerRestriction

/-!
# The external measure

A directional power of the first surviving degree supplies a homogeneous
test. Projecting its direction into the external span gives a test invariant
under translations perpendicular to that span. The normalization is made
once, before the complementary part is chosen.
-/

namespace FJ.Lattices.LongShadows.IntLattice

/-- Substitution of the affine inverse of `p ↦ w - 2p`. -/
theorem PolyFun.layer_part_pullback {n k : Nat} {f : RatVec n → Rat} (hf : PolyFun n k f)
    (w : RatVec n) : PolyFun n k (fun x => f (smulRat (1/2) (subRat w x))) := by
  induction hf with
  | const d c => exact PolyFun.const d c
  | coord d hd i =>
    exact PolyFun.smul (1/2) (PolyFun.sub (PolyFun.const d (w i)) (PolyFun.coord d hd i))
  | add _ _ h₁ h₂ => exact PolyFun.add h₁ h₂
  | smul c _ h => exact PolyFun.smul c h
  | mul _ _ h₁ h₂ => exact PolyFun.mul h₁ h₂
  | mono h _ h' => exact PolyFun.mono h h'


open Classical

variable {n : Nat} (L : IntLattice n)
variable {a w z : IntVec n}

/-- Reindex a sum on lifts by the parts of the reference. -/
theorem layer_sum_parts (w : IntVec n) (F : IntVec n → Rat) :
    sumListRat ((L.shortestLifts w).map F) =
      sumListRat ((L.partsOf w).map fun p => F (subInt w (smulInt 2 p))) := by
  symm
  let ψ : IntVec n → IntVec n := fun x i => (w i - x i) / 2
  have inv : ∀ p : IntVec n, ψ (subInt w (smulInt 2 p)) = p := by
    intro p
    funext j
    simp only [ψ, subInt, smulInt]; omega
  apply sumListRat_map_bij _ _ (L.partsOf_nodup _) (L.shortestLifts_nodup _)
    (fun p => subInt w (smulInt 2 p)) ψ
  · intro p hp
    exact L.mem_shortestLifts.mpr ⟨⟨p, rfl⟩, L.part_to_lift_iff.mp (L.mem_partsOf.mp hp)⟩
  · intro x hx
    obtain ⟨⟨p, rfl⟩, hn⟩ := L.mem_shortestLifts.mp hx
    rw [inv]
    exact L.mem_partsOf.mpr (L.part_to_lift_iff.mpr hn)
  · exact fun p _ => inv p
  · intro x hx
    obtain ⟨p, rfl⟩ := (L.mem_shortestLifts.mp hx).1
    rw [inv]
  · exact fun _ _ => rfl

/-- The first surviving signed moment may be taken to be a directional power on `U a`. -/
theorem exists_layer_direction (ha : L.IsShortest a) :
    ∃ z, L.U a z ∧ sumListRat ((L.shortestLifts a).map fun x =>
      L.ordinarySign a x * (L.dotQ (ofInt x) z) ^ L.sigma a) ≠ 0 := by
  obtain ⟨f, hf, hne⟩ := L.exists_twistedOrder_witness ha (SignChar.trivial n)
  apply Classical.byContradiction
  intro h
  let μ : RatVec n → Rat := fun x => L.ordinarySign a (fun i => (x i).num)
  have hz : VanishesUpTo ((L.shortestLifts a).map ofInt) μ (L.sigma a + 1) := by
    apply (vanishesUpTo_iff_pow_dot L.bilin _ _ _).mpr
    intro d hd z
    rw [List.map_map]
    change sumListRat ((L.shortestLifts a).map fun x =>
      L.ordinarySign a x * (L.dotQ (ofInt x) z) ^ d) = 0
    by_cases hlt : d < L.sigma a
    · have hp := PolyFun.pow (PolyFun.dot_form L.bilin z) d
      rw [Nat.mul_one] at hp
      have hh := L.twistedOrder_vanishes ha (SignChar.trivial n) hlt hp
      simpa [dotQ, twistedSign, SignChar.trivial] using hh
    · have he : d = L.sigma a := by omega
      rw [he]
      apply Classical.byContradiction
      intro hk
      apply h
      refine ⟨L.projU a z, L.projU_mem _ _, ?_⟩
      have heq : ∀ x ∈ L.shortestLifts a, L.dotQ (ofInt x) (L.projU a z) = L.dotQ (ofInt x) z := by
        intro x hx
        exact (L.bilin.dot_comm _ _).trans ((L.projU_dot z (L.U_of_lift hx)).trans (L.bilin.dot_comm _ _))
      intro h0
      apply hk
      refine Eq.trans (sumListRat_map_congr _ ?_) h0
      intro x hx; rw [heq x hx]
  have h0 := hz (L.sigma a) (Nat.lt_succ_self _) f hf
  rw [List.map_map] at h0
  change sumListRat ((L.shortestLifts a).map fun x => L.ordinarySign a x * f (ofInt x)) = 0 at h0
  apply hne
  simpa [twistedSign, SignChar.trivial] using h0

theorem exists_layerTest (ha : L.IsShortest a) : Nonempty (L.LayerTest a) := by
  obtain ⟨z, hz, hne⟩ := L.exists_layer_direction ha
  let S := sumListRat ((L.shortestLifts a).map fun x =>
    L.ordinarySign a x * (L.dotQ (ofInt x) z) ^ L.sigma a)
  refine ⟨⟨fun v => S⁻¹ * (L.dotQ v z) ^ L.sigma a, ?_, ?_, ?_⟩⟩
  · have hp := PolyFun.pow (PolyFun.dot_form L.bilin z) (L.sigma a)
    rw [Nat.mul_one] at hp
    exact hp.smul _
  · intro x y hy
    have h : L.dotQ (addRat x y) z = L.dotQ x z + L.dotQ y z := L.bilin.dot_add_left _ _ _
    rw [h, hy z hz, Rat.add_zero]
  · calc
      _ = S⁻¹ * S := by
        unfold S
        rw [← sumListRat_map_mul_left]
        apply sumListRat_map_congr
        intro x _; grind
      _ = 1 := Rat.inv_mul_cancel _ hne

namespace LayerTest

variable {L} (t : L.LayerTest a)

theorem shift (ha : L.ExternalFor a w) (x : RatVec n) :
    t.Q (addRat x (ofInt w)) = t.Q x := by
  apply t.invariant
  intro u hu
  exact (L.bilin.dot_comm _ _).trans (L.U_orth ha.1 ha.2.1 hu (L.U_self w))

/-- The face at the reference lift has mass one. -/
theorem measure_mass (ha : L.ExternalFor a w) :
    sumListRat ((L.shortestLifts a).map fun x => t.measure w (addInt x w)) = 1 := by
  refine Eq.trans (sumListRat_map_congr _ ?_) t.mass
  intro x _
  have h : subInt (addInt a w) (addInt x w) = subInt a x := by
    funext i; simp only [subInt, addInt]; omega
  rw [measure, ofInt_add, t.shift ha]
  unfold ordinarySign
  rw [h]

/-- Restricting the measure to a finer face with complementary part fixed
does not change its normalization. -/
theorem measure_restrict (ha : L.ExternalFor a w) (hz : L.IsPart w z) (v : IntVec n) :
    t.measure w (addInt v (subInt w z)) = t.measure z v := by
  have h : subInt (addInt a w) (addInt v (subInt w z)) = subInt (addInt a z) v := by
    funext i; simp only [subInt, addInt]; omega
  rw [measure, measure, ofInt_add, t.shift (ha.of_part (L.isPart_complement hz))]
  unfold ordinarySign
  rw [h]

/-- Vanishing on the larger class costs the degree of the external test. -/
theorem measure_vanishes (ha : L.ExternalFor a w)
    {k : Nat} (hk : k < L.normNat w) {H : RatVec n → Rat} (hH : PolyFun n k H) :
    sumListRat ((L.shortestLifts (addInt a w)).map fun v =>
      t.measure w v * H (ofInt v)) = 0 := by
  have hlt : L.sigma a + k < L.sigma (addInt a w) := by rw [ha.sigma_add]; omega
  have h := L.twistedOrder_vanishes ha.1 (SignChar.trivial n) hlt (t.poly.mul hH)
  simpa [measure, twistedSign, SignChar.trivial, Rat.mul_assoc] using h

/-- On the part corresponding to a lift, the measure is the negative of
the first-layer weight formula, in every layer. -/
theorem measure_part (ha : L.ExternalFor a w) (p : IntVec n) :
    t.measure w (subInt (addInt a w) (smulInt 2 p)) = -t.weight p := by
  have h : subInt (addInt a w) (smulInt 2 p) = addInt (subInt a (smulInt 2 p)) w := by
    funext i; simp only [subInt, addInt]; omega
  rw [measure, L.ordinarySign_part, h, ofInt_add, t.shift ha, weight, Rat.neg_neg]

theorem mass_parts : sumListRat ((L.partsOf a).map t.weight) = -1 := by
  have h := t.mass
  rw [L.layer_sum_parts] at h
  simp only [L.ordinarySign_part] at h
  unfold weight
  rw [sumListRat_map_neg, h]

/-- The signed identity on parts, after the affine change of variables. -/
theorem vanishes (ha : L.ExternalFor a w) {k : Nat} (hk : k < L.normNat w)
    {H : RatVec n → Rat} (hH : PolyFun n k H) :
    sumListRat ((L.partsOf (addInt a w)).map fun p => t.weight p * H (ofInt p)) = 0 := by
  have h := t.measure_vanishes ha hk (hH.layer_part_pullback (ofInt (addInt a w)))
  rw [L.layer_sum_parts] at h
  have he : ∀ p : IntVec n, smulRat (1/2)
      (subRat (ofInt (addInt a w)) (ofInt (subInt (addInt a w) (smulInt 2 p)))) = ofInt p := by
    intro p; funext i
    simp only [smulRat, subRat, ofInt, subInt, smulInt, Rat.intCast_sub, Rat.intCast_mul]
    grind
  simp only [t.measure_part ha, he, Rat.neg_mul, sumListRat_map_neg] at h
  grind

end LayerTest
end FJ.Lattices.LongShadows.IntLattice
