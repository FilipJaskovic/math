import FJ.Lattices.LongShadows.UnitsBasic

/-!
# The cost of a single unit

Translating the argument of a polynomial changes only lower degrees.
Consequently the leading moment on the perpendicular complement is
unchanged on either translate. In their signed sum it survives precisely
when the character is negative on the unit. Otherwise multiplying by
the unit coordinate recovers it in one higher degree.
-/

namespace FJ.Lattices.LongShadows.IntLattice

variable {n : Nat}

/-- Finite differences kill constants and lower positive degrees by one. -/
theorem PolyFun.translation_difference {d : Nat} {f : RatVec n → Rat}
    (hf : PolyFun n d f) (a : RatVec n) :
    (d = 0 → ∀ x, f (addRat x a) = f x) ∧
    PolyFun n (d - 1) (fun x => f (addRat x a) - f x) := by
  induction hf with
  | const d c =>
    exact ⟨fun _ _ => rfl, PolyFun.const _ (c - c)⟩
  | coord d hd i =>
    refine ⟨by omega, ?_⟩
    have h : (fun x => addRat x a i - x i) = (fun _ => a i) := by
      funext x; unfold addRat; grind
    rw [h]; exact PolyFun.const _ _
  | @add d f g _ _ ihf ihg =>
    refine ⟨fun hd x => by simp only [ihf.1 hd x, ihg.1 hd x], ?_⟩
    have h : (fun x => (f (addRat x a) + g (addRat x a)) - (f x + g x)) =
        (fun x => (f (addRat x a) - f x) + (g (addRat x a) - g x)) := by
      funext x; grind
    rw [h]; exact PolyFun.add ihf.2 ihg.2
  | @smul d c f _ ih =>
    refine ⟨fun hd x => by simp only [ih.1 hd x], ?_⟩
    have h : (fun x => c * f (addRat x a) - c * f x) =
        (fun x => c * (f (addRat x a) - f x)) := by
      funext x; grind
    rw [h]; exact PolyFun.smul c ih.2
  | @mul d e f g hf hg ihf ihg =>
    refine ⟨fun h x => by simp only [ihf.1 (by omega) x, ihg.1 (by omega) x], ?_⟩
    have h : (fun x => f (addRat x a) * g (addRat x a) - f x * g x) =
        (fun x => (f (addRat x a) - f x) * g (addRat x a) + f x * (g (addRat x a) - g x)) := by
      funext x; grind
    rw [h]
    apply PolyFun.add
    · by_cases hd : d = 0
      · simp only [ihf.1 hd, Rat.sub_self, Rat.zero_mul]
        exact PolyFun.const _ _
      · exact PolyFun.mono (by omega) (PolyFun.mul ihf.2 (PolyFun.comp_add a hg))
    · by_cases he : e = 0
      · simp only [ihg.1 he, Rat.sub_self, Rat.mul_zero]
        exact PolyFun.const _ _
      · exact PolyFun.mono (by omega) (PolyFun.mul hf ihg.2)
  | mono h _ ih =>
    exact ⟨fun hd => ih.1 (by omega), PolyFun.mono (by omega) ih.2⟩

variable (L : IntLattice n) {w t : IntVec n}

/-- Leading twisted moments do not depend on translating the test polynomial. -/
theorem twistedOrder_translate (hw : L.IsShortest w) (χ : SignChar n)
    {d : Nat} {f : RatVec n → Rat} (hf : PolyFun n d f)
    (hd : d ≤ L.twistedOrder χ w) (a : RatVec n) :
    sumListRat ((L.shortestLifts w).map fun x =>
      L.twistedSign χ w x * f (addRat (ofInt x) a)) =
    sumListRat ((L.shortestLifts w).map fun x =>
      L.twistedSign χ w x * f (ofInt x)) := by
  obtain ⟨hz, hdiff⟩ := hf.translation_difference a
  by_cases h : d = 0
  · simp only [hz h]
  · have hv := L.twistedOrder_vanishes hw χ (by omega) hdiff
    have hmul : ∀ u v z : Rat, u * (v - z) = u * v - u * z := by intros; grind
    simp only [hmul, sumListRat_map_sub] at hv
    grind

/-- If the second test is constant on each of the two faces, only its
two values matter in the leading degree of the first test. -/
theorem twistedSum_unit_leading (hw : L.IsShortest w) (hp : L.IsPart w t)
    (ht : L.normI t = 1) (χ : SignChar n) {d : Nat} {f : RatVec n → Rat}
    (hf : PolyFun n d f) (hd : d ≤ L.twistedOrder χ (subInt w t))
    (g : RatVec n → Rat) (u v : Rat)
    (hg : ∀ x ∈ L.shortestLifts (subInt w t),
      g (ofInt (addInt x t)) = u ∧ g (ofInt (subInt x t)) = v) :
    sumListRat ((L.shortestLifts w).map fun x =>
      L.twistedSign χ w x * (f (ofInt x) * g (ofInt x))) =
    (u - (χ.val t : Rat) * v) * sumListRat ((L.shortestLifts (subInt w t)).map fun y =>
      L.twistedSign χ (subInt w t) y * f (ofInt y)) := by
  let μ := L.twistedSign χ (subInt w t)
  let Y := L.shortestLifts (subInt w t)
  have hy := L.residual_shortest hw hp
  have hminus (y : IntVec n) : ofInt (subInt y t) = addRat (ofInt y) (negRat (ofInt t)) := by
    rw [ofInt_sub]; funext i; simp only [subRat, addRat, negRat]; grind
  rw [L.twistedSum_unit hw hp ht χ (fun x => f (ofInt x) * g (ofInt x))]
  calc
    _ = u * sumListRat (Y.map fun y => μ y * f (addRat (ofInt y) (ofInt t))) -
        (χ.val t : Rat) * v *
          sumListRat (Y.map fun y => μ y * f (addRat (ofInt y) (negRat (ofInt t)))) := by
        rw [← sumListRat_map_mul_left, ← sumListRat_map_mul_left, ← sumListRat_map_sub]
        apply sumListRat_map_congr
        intro y hmem
        obtain ⟨hu, hv⟩ := hg y hmem
        rw [hu, hv, hminus, ofInt_add]
        unfold μ; grind
    _ = _ := by
        unfold Y μ
        rw [L.twistedOrder_translate hy χ hf hd, L.twistedOrder_translate hy χ hf hd]
        grind

private theorem unit_leading_const (hw : L.IsShortest w) (hp : L.IsPart w t)
    (ht : L.normI t = 1) (χ : SignChar n) {d : Nat} {f : RatVec n → Rat}
    (hf : PolyFun n d f) (hd : d ≤ L.twistedOrder χ (subInt w t)) :
    sumListRat ((L.shortestLifts w).map fun x => L.twistedSign χ w x * f (ofInt x)) =
    (1 - (χ.val t : Rat)) * sumListRat ((L.shortestLifts (subInt w t)).map fun y =>
      L.twistedSign χ (subInt w t) y * f (ofInt y)) := by
  simpa only [Rat.mul_one] using L.twistedSum_unit_leading hw hp ht χ hf hd
    (fun _ => 1) 1 1 (fun _ _ => ⟨rfl, rfl⟩)

/-- The unit contributes one degree exactly for a positive character value. -/
theorem twistedOrder_unit (hw : L.IsShortest w) (hp : L.IsPart w t)
    (ht : L.normI t = 1) (χ : SignChar n) :
    L.twistedOrder χ w =
      L.twistedOrder χ (subInt w t) + (if χ.val t = 1 then 1 else 0) := by
  have hs := L.residual_shortest hw hp
  apply Nat.le_antisymm
  · obtain ⟨f, hf, hne⟩ := L.exists_twistedOrder_witness hs χ
    rcases χ.pm t with hχ | hχ
    · rw [if_pos hχ]
      apply L.twistedOrder_le_of_nonzero hw χ
        (PolyFun.mul hf (PolyFun.dot_form L.bilin (ofInt t)))
      have hg : ∀ y ∈ L.shortestLifts (subInt w t),
          L.dotQ (ofInt (addInt y t)) (ofInt t) = 1 ∧
          L.dotQ (ofInt (subInt y t)) (ofInt t) = -1 := by
        intro y hy
        change L.dotI t t = 1 at ht
        rw [L.dotQ_ofInt, L.dotQ_ofInt, L.dotI_add_left, L.dotI_sub_left,
          L.residual_lift_orth hw hp hy, ht]
        decide
      have hh := L.twistedSum_unit_leading hw hp ht χ hf (Nat.le_refl _)
        (fun x => L.dotQ x (ofInt t)) 1 (-1) hg
      rw [hh, hχ]
      grind
    · rw [if_neg (by omega), Nat.add_zero]
      apply L.twistedOrder_le_of_nonzero hw χ hf
      rw [L.unit_leading_const hw hp ht χ hf (Nat.le_refl _), hχ]
      grind
  · apply Classical.byContradiction
    intro hlt
    obtain ⟨f, hf, hne⟩ := L.exists_twistedOrder_witness hw χ
    have hd : L.twistedOrder χ w ≤ L.twistedOrder χ (subInt w t) := by split at hlt <;> omega
    apply hne
    rw [L.unit_leading_const hw hp ht χ hf hd]
    by_cases hχ : χ.val t = 1
    · rw [hχ]; grind
    · rw [if_neg hχ] at hlt
      rw [L.twistedOrder_vanishes hs χ (by omega) hf, Rat.mul_zero]

/-- Twisted deficit counts a negative unit once and a positive unit zero times. -/
theorem twistedDeficit_unit (hw : L.IsShortest w) (hp : L.IsPart w t)
    (ht : L.normI t = 1) (χ : SignChar n) :
    L.twistedDeficit χ w =
      L.twistedDeficit χ (subInt w t) + (if χ.val t = -1 then 1 else 0) := by
  have := L.twistedOrder_le_norm (L.residual_shortest hw hp) χ
  unfold twistedDeficit
  rw [L.twistedOrder_unit hw hp ht, ← L.residual_normNat_unit hp ht]
  rcases χ.pm t with h | h <;> rw [h] <;> simp <;> omega

theorem sigma_unit (hw : L.IsShortest w) (hp : L.IsPart w t) (ht : L.normI t = 1) :
    L.sigma w = L.sigma (subInt w t) + 1 := by
  exact L.twistedOrder_unit hw hp ht (SignChar.trivial n)

theorem loss_unit (hw : L.IsShortest w) (hp : L.IsPart w t) (ht : L.normI t = 1) :
    L.loss w = L.loss (subInt w t) := by
  unfold loss
  rw [L.sigma_unit hw hp ht, ← L.residual_normNat_unit hp ht]
  omega

end FJ.Lattices.LongShadows.IntLattice
