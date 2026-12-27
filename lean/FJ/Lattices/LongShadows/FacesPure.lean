import FJ.Lattices.LongShadows.FacesOrder
import FJ.Lattices.LongShadows.Layer

/-!
# Purity of a nonzero face of exponent zero

The complementary part gives a third external family. Reorienting the
selected layer points by their signs on the face gives one representative
per color. Their sum recovers the prescribed half difference.
-/
namespace FJ.Lattices.LongShadows.IntLattice.LeadingList

variable {n m : Nat} {L : IntLattice n} {a b w : IntVec n}
variable (T : L.LeadingList a b w m) {x z : IntVec n} {i j : Fin m}

/-- On a negative coordinate the complementary representative in the
external vector reverses the form on the whole original span. -/
private def oriented (z : IntVec n) (i : Fin m) : IntVec n :=
  if T.h z i = 1 then T.p i else subInt a (T.p i)

private theorem oriented_first (hx : x ∈ L.shortestLifts w) (hz : L.IsPart x z)
    (hi : T.h z i ≠ 0) : L.FirstLayer a z (T.oriented z i) := by
  have haz : L.dotI a z = 0 := (T.ha.of_lift hx |>.of_part hz).2.1
  have hnorm := (T.p_first i).norm
  have ht := T.h_ternary ⟨x, hx, hz⟩ i
  have hp : L.dotI (T.p i) z = T.h z i := rfl
  by_cases h : T.h z i = 1
  · rw [oriented, if_pos h]
    refine ⟨?_, hp.trans h⟩
    unfold IsPart
    rw [L.dotI_add_left, L.dotI_comm z, hp, h, hnorm]
  · have hm : T.h z i = -1 := by omega
    rw [oriented, if_neg h]
    have hsub : L.dotI (subInt a (T.p i)) z = 1 := by
      rw [L.dotI_sub_left, haz, hp, hm]
      rfl
    refine ⟨?_, hsub⟩
    unfold IsPart
    rw [L.dotI_add_left, L.dotI_comm z, hsub, L.dotI_sub_right, L.normI_sub, hnorm]
    change L.normI a - L.dotI a (T.p i) + 1 = _
    omega

private theorem oriented_dot (ht : IsTernary (T.h z)) (hi : T.h z i ≠ 0)
    {v : RatVec n} (hv : L.U w v) :
    L.dotQ (ofInt (T.oriented z i)) v = (T.h z i : Rat) * L.dotQ (T.f i) v := by
  by_cases h : T.h z i = 1
  · rw [oriented, if_pos h, T.p_dot i hv, h]
    simp
  · have hm : T.h z i = -1 := by have := ht i; omega
    rw [oriented, if_neg h, ofInt_sub, hm]
    apply Eq.trans (L.bilin.dot_sub_left _ _ _)
    change L.dotQ (ofInt a) v - L.dotQ (ofInt (T.p i)) v = _
    rw [T.p_dot i hv, L.U_orth T.ha.1 T.ha.2.1 (L.U_self a) hv]
    grind

private theorem oriented_inj (hx : x ∈ L.shortestLifts w) (ht : IsTernary (T.h z))
    (hi : T.h z i ≠ 0) (hj : T.h z j ≠ 0)
    (he : L.projU x (ofInt (T.oriented z i)) = L.projU x (ofInt (T.oriented z j))) : i = j := by
  rw [L.projU_eq_of_lift hx] at he
  have heq := L.projU_eq_iff.mp he
  have hs := heq _ (L.U_self w)
  rw [T.oriented_dot ht hi (L.U_self w), T.oriented_dot ht hj (L.U_self w),
    T.f_dot_w, T.f_dot_w, Rat.mul_one, Rat.mul_one] at hs
  apply T.f_inj
  apply L.U_ext (T.f_mem i) (T.f_mem j)
  intro v hv
  have hv' := heq v hv
  rw [T.oriented_dot ht hi hv, T.oriented_dot ht hj hv, hs] at hv'
  have hn := rat_intCast_ne_zero hj
  grind

private theorem oriented_sum (ht : IsTernary (T.h z)) {v : RatVec n} (hv : L.U w v) :
    sumListRat (((List.finRange m).filter fun i => T.h z i != 0).map fun i =>
      L.dotQ (ofInt (T.oriented z i)) v) = L.dotQ (T.F (T.h z)) v := by
  rw [T.F_dot, sumFinRat]
  generalize List.finRange m = I
  induction I with
  | nil => rfl
  | cons i I ih =>
    rw [List.filter_cons, List.map_cons, sumListRat_cons]
    by_cases hi : T.h z i = 0
    · simp [hi, ih, Rat.zero_add]
    · have h : (T.h z i != 0) = true := by simp [hi]
      rw [if_pos h, List.map_cons, sumListRat_cons, ih, T.oriented_dot ht hi hv]

include T in
private theorem replace_partition (hx : x ∈ L.shortestLifts w) :
    L.IsShortest (addInt (addInt a b) x) := by
  have h : L.dotI (addInt a b) w = 0 := by
    rw [L.dotI_add_left, T.ha.2.1, T.hb.2.1]
    rfl
  have hmem := (L.partition_sub_orth T.hshort h (L.self_mem_shortestLifts _) hx).2
  obtain ⟨hs, hn⟩ := L.mem_shortestLifts.mp hmem
  exact IsShortest.of_sameMod2_eq_norm L T.hshort hs hn

/-- Lemma 4.1, the vector identity. A nonzero face at exponent zero has no
component outside the signed sum of the forms on its support. -/
theorem pure (hx : x ∈ L.shortestLifts w) (hz : L.IsPart x z)
    (hj : L.normNat z = ternarySupport (T.h z)) (hne : T.faceMass z ≠ 0) :
    ofInt z = T.F (T.h z) := by
  have hc := T.external_complement hx hz hj hne
  have ht := T.h_ternary ⟨x, hx, hz⟩
  let I := (List.finRange m).filter fun i => T.h z i != 0
  have hI : I.Nodup := (List.nodup_finRange _).filter _
  have hn : ∀ i ∈ I, T.h z i ≠ 0 := fun _ hi => by simpa using (List.mem_filter.mp hi).2
  have hU : L.U w (ofInt z) := by
    rw [← L.U_eq_of_lift hx]
    exact L.U_of_part hz
  apply L.U_ext hU (T.F_mem _)
  intro v hv
  rw [← T.oriented_sum ht hv]
  symm
  exact L.layer_representatives (T.ha.of_lift hx) (T.hb.of_lift hx) T.hab (T.replace_partition hx)
    hz hc I hI hj.symm (T.oriented z)
    (fun i hi => T.oriented_first hx hz (hn i hi))
    (fun i hi j hj' => T.oriented_inj hx ht (hn i hi) (hn j hj'))
    (by rw [L.U_eq_of_lift hx]; exact hv)

/-- The forward direction of the correspondence between nonzero constant
faces and ternary relations. The inverse is given by `faceMass_ternary`. -/
theorem faceMass_pure (hz : ∃ x ∈ L.shortestLifts w, L.dotI x z = L.normI z)
    (hj : L.normNat z = ternarySupport (T.h z)) (hne : T.faceMass z ≠ 0) :
    T.H (T.h z) ∧ z = T.lift (T.h z) := by
  obtain ⟨x, hx, hp⟩ := hz
  have he := T.pure hx hp hj hne
  have hU : L.U w (ofInt z) := by rw [he]; exact T.F_mem _
  have hH : T.H (T.h z) := by
    refine ⟨⟨z, he⟩, fun i => ?_⟩
    rw [← he, T.h_cast hU i]
  exact ⟨hH, ofInt_inj (he.trans (T.lift_spec hH).symm)⟩

/-- The mutually inverse maps in the constant term correspondence. -/
theorem pure_iff :
    L.normNat z = ternarySupport (T.h z) ∧ T.faceMass z ≠ 0 ↔
      T.H (T.h z) ∧ IsTernary (T.h z) ∧ z = T.lift (T.h z) := by
  constructor
  · rintro ⟨hj, hne⟩
    have hz := T.face_nonempty hne
    obtain ⟨hH, he⟩ := T.faceMass_pure hz hj hne
    exact ⟨hH, T.h_ternary hz, he⟩
  · rintro ⟨hH, ht, he⟩
    have hn := T.lift_norm hH ht
    have hm := T.faceMass_ne_zero hH ht
    rw [← he] at hn hm
    exact ⟨hn, hm⟩

end FJ.Lattices.LongShadows.IntLattice.LeadingList
