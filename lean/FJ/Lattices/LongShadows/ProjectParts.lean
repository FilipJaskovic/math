import FJ.Lattices.LongShadows.ProjectCharacter
import FJ.Lattices.LongShadows.ProjectPivot
import FJ.Lattices.LongShadows.LayerMoment

/-!
# Shortest representatives and parts under a single projection

The norm and the scalar product with the reference both change by the
same bit on the distinguished lift. In particular shortestness descends,
and the projected parts correspond exactly to the original parts with
integral coordinate. This also identifies all shortest representatives
of the smaller class.
-/

namespace FJ.Lattices.LongShadows.IntLattice.AxisProjection

open Classical

variable {n : Nat} {L : IntLattice n} {v : RatVec n}
    (P : L.AxisProjection v) {a z p : IntVec n} {A Z : IntVec P.r}

theorem lift_dot (x y : IntVec P.r) :
    L.dotI (P.lift x) (P.lift y) = P.M.dotI x y + P.η x * P.η y := by
  apply Rat.intCast_inj.mp
  rw [← L.dotQ_ofInt, P.lift_spec, P.lift_spec]
  simp only [L.dotQ_add_left, L.dotQ_add_right, L.dotQ_smul_left, L.dotQ_smul_right,
    L.dotQ_comm v (P.emb _), P.emb_orth, P.emb_dot, P.unit, P.M.dotQ_ofInt,
    Rat.intCast_add, Rat.intCast_mul]
  grind

theorem lift_norm (x : IntVec P.r) :
    L.normI (P.lift x) = P.M.normI x + P.η x := by
  change L.dotI (P.lift x) (P.lift x) = P.M.dotI x x + P.η x
  rw [P.lift_dot]
  rcases P.bit x with h | h <;> rw [h] <;> omega

theorem lift_normNat (x : IntVec P.r) :
    L.normNat (P.lift x) = P.M.normNat x + (P.η x).toNat := by
  have := P.bit x
  have := L.normNat_cast (P.lift x)
  have := P.M.normNat_cast x
  have := P.lift_norm x
  omega

theorem lift_parity (x : IntVec P.r) :
    (-1 : Rat) ^ L.normNat (P.lift x) =
      (-1 : Rat) ^ P.M.normNat x * (1 - 2 * (P.η x : Rat)) := by
  rw [P.lift_normNat]
  rcases P.bit x with h | h
  · rw [h, show (0 : Int).toNat = 0 by rfl, Nat.add_zero]
    grind
  · rw [h, show (1 : Int).toNat = 1 by rfl, Rat.pow_succ]
    grind

theorem exists_lift_of_bit (h : L.dotQ (ofInt p) v = 0 ∨ L.dotQ (ofInt p) v = 1) :
    ∃ y, P.lift y = p := by
  have he : ∃ l : Int, (l = 0 ∨ l = 1) ∧ L.dotQ (ofInt p) v = (l : Rat) := by
    rcases h with h | h
    · exact ⟨0, Or.inl rfl, h⟩
    · exact ⟨1, Or.inr rfl, h⟩
  obtain ⟨l, hl, hh⟩ := he
  obtain ⟨y, hy⟩ := P.proj_int hh
  refine ⟨y, (P.lift_unique ?_ hl).1⟩
  rw [hy, P.emb_proj, hh]
  funext j
  simp only [subRat, addRat]
  grind

/-- An unchanged vector in the perpendicular hyperplane. -/
theorem lift_fixed (ha : P.emb (ofInt A) = ofInt a) : P.lift A = a ∧ P.η A = 0 := by
  refine P.lift_unique ?_ (Or.inl rfl)
  rw [ha]
  funext j
  simp [addRat, smulRat, Rat.add_zero]

theorem fixed_norm (ha : P.emb (ofInt A) = ofInt a) : P.M.normNat A = L.normNat a := by
  obtain ⟨he, hη⟩ := P.lift_fixed ha
  rw [← he, P.lift_normNat, hη]
  rfl

theorem fixed_add_ref (ha : P.emb (ofInt A) = ofInt a)
    (hz : P.emb (ofInt Z) = subRat (ofInt z) v) :
    P.emb (ofInt (addInt A Z)) = subRat (ofInt (addInt a z)) v := by
  rw [ofInt_add, ofInt_add, P.emb_add, ha, hz]
  funext i
  simp only [addRat, subRat]
  grind

/-- A reference whose coordinate is one. -/
theorem lift_ref (hz : P.emb (ofInt Z) = subRat (ofInt z) v) :
    P.lift Z = z ∧ P.η Z = 1 := by
  refine P.lift_unique ?_ (Or.inr rfl)
  rw [hz]
  funext i
  simp only [addRat, subRat, smulRat]
  grind

theorem ref_coord (hz : P.emb (ofInt Z) = subRat (ofInt z) v) :
    L.dotQ (ofInt z) v = 1 := by
  obtain ⟨he, hη⟩ := P.lift_ref hz
  rw [← he, P.lift_coord, hη]
  rfl

theorem proj_ref (hz : P.emb (ofInt Z) = subRat (ofInt z) v) :
    P.proj (ofInt z) = ofInt Z := by
  rw [← (P.lift_ref hz).1, P.proj_lift]

theorem ref_norm (hz : P.emb (ofInt Z) = subRat (ofInt z) v) :
    P.M.normNat Z + 1 = L.normNat z := by
  obtain ⟨he, hη⟩ := P.lift_ref hz
  rw [← he, P.lift_normNat, hη]
  rfl

theorem ref_dot (hz : P.emb (ofInt Z) = subRat (ofInt z) v) (y : IntVec P.r) :
    L.dotI z (P.lift y) = P.M.dotI Z y + P.η y := by
  obtain ⟨he, hη⟩ := P.lift_ref hz
  rw [← he, P.lift_dot, hη, Int.one_mul]

theorem fixed_dot_ref (ha : P.emb (ofInt A) = ofInt a)
    (hz : P.emb (ofInt Z) = subRat (ofInt z) v) : P.M.dotI A Z = L.dotI a z := by
  obtain ⟨he, hη⟩ := P.lift_fixed ha
  rw [← he, L.dotI_comm, P.ref_dot hz, hη, Int.add_zero, P.M.dotI_comm]

theorem shortest_ref (hz : P.emb (ofInt Z) = subRat (ofInt z) v) (hs : L.IsShortest z) :
    P.M.IsShortest Z := by
  apply (P.M.isShortest_iff_parts _).mpr
  intro y
  have h := (L.isShortest_iff_parts _).mp hs (P.lift y)
  rw [P.ref_dot hz, P.lift_norm] at h
  omega

theorem part_ref (hz : P.emb (ofInt Z) = subRat (ofInt z) v) (y : IntVec P.r) :
    L.IsPart z (P.lift y) ↔ P.M.IsPart Z y := by
  unfold IsPart
  rw [P.ref_dot hz, P.lift_norm]
  omega

/-- Equation (lift), oriented from the projected parts back to the original ones. -/
theorem parts_perm (hz : P.emb (ofInt Z) = subRat (ofInt z) v) :
    ((P.M.partsOf Z).map P.lift).Perm ((L.partsOf z).filter fun p =>
      decide (L.dotQ (ofInt p) v = 0 ∨ L.dotQ (ofInt p) v = 1)) := by
  apply (List.perm_ext_iff_of_nodup
    (nodup_map_on (P.M.partsOf_nodup Z) (fun _ _ _ _ h => P.lift_inj h))
    ((L.partsOf_nodup z).filter _)).mpr
  intro p
  simp only [List.mem_map, List.mem_filter, L.mem_partsOf, P.M.mem_partsOf, decide_eq_true_eq]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨(P.part_ref hz y).mpr hy, ?_⟩
    rw [P.lift_coord]
    rcases P.bit y with h | h <;> simp [h]
  · rintro ⟨hp, hbit⟩
    obtain ⟨y, rfl⟩ := P.exists_lift_of_bit hbit
    exact ⟨y, (P.part_ref hz y).mp hp, rfl⟩

/-- Reindex a measure that vanishes on the half-integral parts. -/
theorem sum_parts (hz : P.emb (ofInt Z) = subRat (ofInt z) v) (hr : L.AxisRange z v)
    (f : IntVec P.r → Rat) (g : IntVec n → Rat)
    (hfg : ∀ y, P.M.IsPart Z y → f y = g (P.lift y))
    (hhalf : ∀ p, L.IsPart z p → L.dotQ (ofInt p) v = 1 / 2 → g p = 0) :
    sumListRat ((P.M.partsOf Z).map f) = sumListRat ((L.partsOf z).map g) := by
  calc
    _ = sumListRat (((P.M.partsOf Z).map P.lift).map g) := by
      rw [List.map_map]
      exact sumListRat_map_congr _ fun y hy => hfg y (P.M.mem_partsOf.mp hy)
    _ = sumListRat (((L.partsOf z).filter fun p =>
        decide (L.dotQ (ofInt p) v = 0 ∨ L.dotQ (ofInt p) v = 1)).map g) :=
      sumListRat_perm ((P.parts_perm hz).map g)
    _ = _ := by
      rw [layer_filter_sum]
      apply sumListRat_map_congr
      intro p hp
      split
      · rfl
      · rename_i h
        have hpart := L.mem_partsOf.mp hp
        exact (hhalf p hpart ((hr p hpart).resolve_left (fun h₀ => h (.inl h₀)) |>.resolve_right
          (fun h₁ => h (.inr h₁)))).symm

theorem proj_representative (hz : P.emb (ofInt Z) = subRat (ofInt z) v)
    (y : IntVec P.r) :
    P.proj (ofInt (subInt z (smulInt 2 (P.lift y)))) = ofInt (subInt Z (smulInt 2 y)) := by
  rw [ofInt_sub, ofInt_sub, ofInt_smul, ofInt_smul, P.proj_sub, P.proj_smul,
    P.proj_ref hz, P.proj_lift]

theorem representative_coord (hz : P.emb (ofInt Z) = subRat (ofInt z) v) (p : IntVec n) :
    L.dotQ (ofInt (subInt z (smulInt 2 p))) v = 1 - 2 * L.dotQ (ofInt p) v := by
  rw [ofInt_sub, ofInt_smul, L.dotQ_sub_left, L.dotQ_smul_left, P.ref_coord hz]
  rfl

private theorem lift_representative (hz : P.emb (ofInt Z) = subRat (ofInt z) v)
    (hr : L.AxisBits z v) {x : IntVec n} (hx : x ∈ L.shortestLifts z) :
    ∃ y, P.M.IsPart Z y ∧ x = subInt z (smulInt 2 (P.lift y)) := by
  obtain ⟨⟨p, rfl⟩, hn⟩ := L.mem_shortestLifts.mp hx
  have hp := L.part_to_lift_iff.mpr hn
  obtain ⟨y, rfl⟩ := P.exists_lift_of_bit (hr p hp)
  exact ⟨y, (P.part_ref hz y).mp hp, rfl⟩

theorem proj_surj (hz : P.emb (ofInt Z) = subRat (ofInt z) v) (hr : L.AxisBits z v)
    (x : IntVec n) (hx : x ∈ L.shortestLifts z) :
    ∃ y ∈ P.M.shortestLifts Z, P.proj (ofInt x) = ofInt y := by
  obtain ⟨p, hp, rfl⟩ := P.lift_representative hz hr hx
  exact ⟨_, P.M.mem_shortestLifts.mpr ⟨⟨p, rfl⟩, P.M.part_to_lift_iff.mp hp⟩,
    P.proj_representative hz p⟩

theorem proj_inj_on_lifts (hz : P.emb (ofInt Z) = subRat (ofInt z) v) (hr : L.AxisBits z v)
    {x x' : IntVec n} (hx : x ∈ L.shortestLifts z) (hx' : x' ∈ L.shortestLifts z)
    (he : P.proj (ofInt x) = P.proj (ofInt x')) : x = x' := by
  obtain ⟨p, _, rfl⟩ := P.lift_representative hz hr hx
  obtain ⟨p', _, rfl⟩ := P.lift_representative hz hr hx'
  rw [P.proj_representative hz, P.proj_representative hz] at he
  have h : p = p' := by
    funext j
    have hj := congrFun (ofInt_inj he) j
    simp only [subInt, smulInt] at hj
    omega
  rw [h]

theorem proj_lifts (hz : P.emb (ofInt Z) = subRat (ofInt z) v) (hr : L.AxisBits z v)
    (y : IntVec P.r) :
    y ∈ P.M.shortestLifts Z ↔ ∃ x ∈ L.shortestLifts z, P.proj (ofInt x) = ofInt y := by
  constructor
  · intro hy
    obtain ⟨⟨p, rfl⟩, hn⟩ := P.M.mem_shortestLifts.mp hy
    have hp := (P.part_ref hz p).mpr (P.M.part_to_lift_iff.mpr hn)
    exact ⟨_, L.mem_shortestLifts.mpr ⟨⟨P.lift p, rfl⟩, L.part_to_lift_iff.mp hp⟩,
      P.proj_representative hz p⟩
  · rintro ⟨x, hx, he⟩
    obtain ⟨y', hy', he'⟩ := P.proj_surj hz hr x hx
    exact ofInt_inj (he'.symm.trans he) ▸ hy'

/-- The extra unit lines are all labelled by the nonzero bit. -/
theorem new_unit_bit (hz : P.emb (ofInt Z) = subRat (ofInt z) v) (hno : L.NoUnitPart z)
    {y : IntVec P.r} (hp : P.M.IsPart Z y) (hu : P.M.normI y = 1) : P.η y = 1 := by
  have hn := hno (P.lift y) ((P.part_ref hz y).mpr hp)
  rw [P.lift_norm, hu] at hn
  have := P.bit y
  omega

theorem new_unit_flip (hz : P.emb (ofInt Z) = subRat (ofInt z) v)
    (ξ : SignChar n) (ht : ξ.val P.twice = 1) (hno : L.NoUnitPart z) (y : IntVec P.r)
    (hp : P.M.IsPart Z y) (hu : P.M.normI y = 1) :
    (P.switch ξ ht).val y = -(P.descend ξ ht).val y := by
  change (P.descend ξ ht).val y * (if P.η y = 0 then 1 else -1) = _
  rw [P.new_unit_bit hz hno hp hu]
  simp

end FJ.Lattices.LongShadows.IntLattice.AxisProjection
