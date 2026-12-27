import FJ.Lattices.LongShadows.FacesMass

/-!
# The cost of a face

After fixing a half difference, translate to the complementary class.
Every prescribed sign becomes a constant. A nonzero mass then detects
that class in degree at most the number of unprescribed signs.
-/
namespace FJ.Lattices.LongShadows.IntLattice.LeadingList

open Classical

variable {n m : Nat} {L : IntLattice n} {a b w : IntVec n}
variable (T : L.LeadingList a b w m) {x₀ x z : IntVec n}

private theorem sub_add (x z : IntVec n) : addInt (subInt x z) z = x := by
  funext i; simp [addInt, subInt]

private theorem add_sub (y z : IntVec n) : subInt (addInt y z) z = y := by
  funext i; simp [addInt, subInt]

private theorem split_part (hw : L.IsShortest w) (hx₀ : x₀ ∈ L.shortestLifts w)
    (hz : L.IsPart x₀ z) :
    L.IsShortest (addInt (subInt x₀ z) z) ∧ L.dotI (subInt x₀ z) z = 0 := by
  obtain ⟨hs, hn⟩ := L.mem_shortestLifts.mp hx₀
  rw [sub_add, L.dotI_comm]
  exact ⟨IsShortest.of_sameMod2_eq_norm L hw hs hn, (L.isPart_iff_orth _ _).mp hz⟩

/-- Translation by the fixed part identifies the whole complementary class with the face. -/
theorem mem_complement (hw : L.IsShortest w) (hx₀ : x₀ ∈ L.shortestLifts w) (hz : L.IsPart x₀ z) :
    subInt x z ∈ L.shortestLifts (subInt x₀ z) ↔
      x ∈ L.shortestLifts w ∧ L.dotI x z = L.normI z := by
  obtain ⟨hs₀, hn₀⟩ := L.mem_shortestLifts.mp hx₀
  constructor
  · intro hx
    obtain ⟨hs, ho⟩ := split_part hw hx₀ hz
    obtain ⟨h, hx'⟩ := L.partition_sub_orth hs ho hx (L.self_mem_shortestLifts z)
    rw [sub_add, sub_add] at hx'
    obtain ⟨hs', hn'⟩ := L.mem_shortestLifts.mp hx'
    rw [L.dotI_sub_left] at h
    exact ⟨L.mem_shortestLifts.mpr ⟨hs₀.trans hs', hn'.trans hn₀⟩,
      show L.dotI x z = L.dotI z z by omega⟩
  · rintro ⟨hx, h⟩
    obtain ⟨hs, hn⟩ := L.mem_shortestLifts.mp hx
    obtain ⟨p, hp⟩ := hs₀.symm.trans hs
    refine L.mem_shortestLifts.mpr ⟨⟨p, ?_⟩, ?_⟩
    · rw [hp]
      funext i; simp only [subInt]; omega
    · unfold IsPart at hz
      rw [L.normI_sub, L.normI_sub, hn₀, hn, h, hz]

/-- On the translated face replace exactly the fixed factors by their signed values. -/
private def complementTest (z : IntVec n) (y : RatVec n) : Rat :=
  finProdRat (fun i =>
    if T.h z i = 0 then L.dotQ (addRat y (ofInt z)) (T.f i) else (T.h z i : Rat))

private theorem complementTest_degree (z : IntVec n) :
    PolyFun n (m - ternarySupport (T.h z)) (T.complementTest z) := by
  have go : ∀ I : List (Fin m), PolyFun n (I.length - (I.filter fun i => T.h z i != 0).length)
      (fun y => I.foldr (fun i r =>
        (if T.h z i = 0 then L.dotQ (addRat y (ofInt z)) (T.f i) else (T.h z i : Rat)) * r) 1) := by
    intro I
    induction I with
    | nil => exact PolyFun.const _ _
    | cons i I ih =>
      have hle := List.length_filter_le (fun j => T.h z j != 0) I
      by_cases hi : T.h z i = 0
      · simp only [List.length_cons, List.filter_cons, hi, bne_self_eq_false, Bool.false_eq_true,
          if_false, List.foldr_cons, if_true]
        exact PolyFun.mono (by omega)
          (PolyFun.mul (PolyFun.comp_add (ofInt z) (PolyFun.dot_form L.bilin (T.f i))) ih)
      · have hb : (T.h z i != 0) = true := by simp [hi]
        simp only [List.length_cons, List.filter_cons, hb, if_true, List.foldr_cons, hi, if_false]
        exact PolyFun.mono (by omega) (PolyFun.smul (T.h z i : Rat) ih)
  have hp := go (List.finRange m)
  rw [List.length_finRange] at hp
  unfold complementTest finProdRat
  simp only [List.foldr_map]
  exact hp

private theorem complementTest_eval (hx : x ∈ L.shortestLifts w) (hz : L.IsPart x z) :
    T.complementTest z (ofInt (subInt x z)) = finProdRat (T.s x) := by
  unfold complementTest
  apply congrArg finProdRat
  funext i
  by_cases hi : T.h z i = 0
  · rw [if_pos hi, ← ofInt_add, sub_add]
    exact L.bilin.dot_comm _ _
  · rw [if_neg hi]
    exact (T.matches_of_part hx hz i hi).symm

private theorem faceMass_filter (z : IntVec n) :
    T.faceMass z = sumListRat (((L.shortestLifts w).filter fun x =>
      decide (L.dotI x z = L.normI z)).map T.eps) := by
  unfold faceMass
  generalize L.shortestLifts w = X
  induction X with
  | nil => rfl
  | cons x X ih =>
    by_cases h : L.dotI x z = L.normI z <;> simp [h, ih, Rat.zero_add]

private theorem complement_moment (hx₀ : x₀ ∈ L.shortestLifts w) (hz : L.IsPart x₀ z) :
    L.ordinarySign w x₀ * T.faceMass z =
    sumListRat ((L.shortestLifts (subInt x₀ z)).map fun y =>
      L.twistedSign (SignChar.trivial n) (subInt x₀ z) y * T.complementTest z (ofInt y)) := by
  rw [T.faceMass_filter, ← sumListRat_map_mul_left]
  apply sumListRat_map_bij _ _ ((L.shortestLifts_nodup _).filter _) (L.shortestLifts_nodup _)
    (fun x => subInt x z) (fun y => addInt y z)
  · intro x hx
    rw [mem_complement T.hw hx₀ hz]
    simpa only [List.mem_filter, decide_eq_true_eq] using hx
  · intro y hy
    simp only [List.mem_filter, decide_eq_true_eq, ← mem_complement T.hw hx₀ hz, add_sub]
    exact hy
  · exact fun x _ => sub_add x z
  · exact fun y _ => add_sub y z
  · intro x hx
    simp only [List.mem_filter, decide_eq_true_eq] at hx
    have hs : L.ordinarySign (subInt x₀ z) (subInt x z) = L.ordinarySign w x₀ * L.ordinarySign w x := by
      have he : subInt (subInt x₀ z) (subInt x z) = subInt x₀ x := by
        funext i; simp only [subInt]; omega
      unfold ordinarySign
      rw [he]
      exact (L.halfDiff_add_halfSum hx₀ hx.1).2.2
    rw [T.complementTest_eval hx.1 hx.2, twistedSign, hs, eps]
    simp [SignChar.trivial, Rat.mul_assoc]

/-- A nonzero face detects the signs of its complement after removing all fixed factors. -/
theorem complement_order_le (hx₀ : x₀ ∈ L.shortestLifts w) (hz : L.IsPart x₀ z)
    (hne : T.faceMass z ≠ 0) :
    L.sigma (subInt x₀ z) ≤ m - ternarySupport (T.h z) := by
  obtain ⟨hs, ho⟩ := split_part T.hw hx₀ hz
  have hc := L.partition_sub_shortest_left hs ho
  apply L.twistedOrder_le_of_nonzero hc (SignChar.trivial n) (T.complementTest_degree z)
  rw [← T.complement_moment hx₀ hz]
  have hn : ∀ k : Nat, (-1 : Rat) ^ k ≠ 0 := by
    intro k
    induction k with
    | zero => decide
    | succ k ih => rw [Rat.pow_succ]; grind
  exact fun h => hne ((Rat.mul_eq_zero.mp h).resolve_left (hn _))

include T in
/-- The order on the complementary class can fall by at most the norm removed. -/
theorem complement_order_ge (hx₀ : x₀ ∈ L.shortestLifts w) (hz : L.IsPart x₀ z) :
    m ≤ L.sigma (subInt x₀ z) + L.normNat z := by
  obtain ⟨hs, ho⟩ := split_part T.hw hx₀ hz
  have hc := L.partition_sub_shortest_left hs ho
  have hm := L.loss_mono hs ho
  rw [sub_add] at hm hs
  have hs₀ := L.sigma_eq_of_mem_shortestLifts T.hw hx₀
  have hn := L.normNat_cast (subInt x₀ z)
  unfold IsPart at hz
  rw [L.normI_sub, hz] at hn
  have := L.normNat_cast x₀
  have := L.normNat_cast z
  have := (L.sigma_parity hs).2
  have := (L.sigma_parity hc).2
  have := T.length_eq
  omega

/-- Lemma 4.1, the vanishing assertion. -/
theorem faceMass_negative (hz : ∃ x ∈ L.shortestLifts w, L.dotI x z = L.normI z)
    (hj : L.normNat z < ternarySupport (T.h z)) : T.faceMass z = 0 := by
  obtain ⟨x, hx, hp⟩ := hz
  apply Classical.byContradiction
  intro hne
  have := T.complement_order_le hx hp hne
  have := T.complement_order_ge hx hp
  have := ternarySupport_le (T.h z)
  omega

/-- At exponent zero the orthogonal complement retains the entire loss. -/
theorem external_complement (hx₀ : x₀ ∈ L.shortestLifts w) (hz : L.IsPart x₀ z)
    (hj : L.normNat z = ternarySupport (T.h z)) (hne : T.faceMass z ≠ 0) :
    L.ExternalFor (subInt x₀ z) z := by
  obtain ⟨hs, ho⟩ := split_part T.hw hx₀ hz
  have hc := L.partition_sub_shortest_left hs ho
  refine ⟨hs, ho, ?_⟩
  rw [sub_add] at hs ⊢
  have hs₀ := L.sigma_eq_of_mem_shortestLifts T.hw hx₀
  have hn := L.normNat_cast (subInt x₀ z)
  have := T.complement_order_le hx₀ hz hne
  have := T.complement_order_ge hx₀ hz
  have := ternarySupport_le (T.h z)
  unfold IsPart at hz
  rw [L.normI_sub, hz] at hn
  have := L.normNat_cast x₀
  have := L.normNat_cast z
  have := (L.sigma_parity hs).2
  have := (L.sigma_parity hc).2
  have := T.length_eq
  omega

end FJ.Lattices.LongShadows.IntLattice.LeadingList
