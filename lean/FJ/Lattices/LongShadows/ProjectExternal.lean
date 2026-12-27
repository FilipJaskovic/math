import FJ.Lattices.LongShadows.ProjectMoments
import FJ.Lattices.LongShadows.LayerIsometry

/-!
# Survival of external parts

The projected face is the disjoint union of the original face and
the points of the first layer whose coordinate is one. The total weight
of the half entries vanishes by comparing the first two moments. The two
pieces therefore contribute one each to the projected moment.
-/

namespace FJ.Lattices.LongShadows.IntLattice

open Classical

variable {n : Nat} {L : IntLattice n} {v : RatVec n} {a w : IntVec n}

namespace LayerTest

variable (t : L.LayerTest a)

/-- The weights need not be positive. The quadratic selector for the
middle coordinate has zero total by the two first-layer identities. -/
theorem half_mass (ha : L.ExternalFor a w) (hv : L.U w v)
    (hu : L.dotQ v v = 1) (hw : L.dotQ (ofInt w) v = 1) (hr : L.AxisRange (addInt a w) v) :
    sumListRat (((L.firstLayer a w).filter fun p =>
      decide (L.dotQ (ofInt p) v = 1 / 2)).map t.weight) = 0 := by
  have h₁ := t.first_moment ha (fun _ hx => L.U_orth ha.1 ha.2.1 hx hv)
  have h₂ := t.isometry ha hv hv
  rw [layer_filter_sum]
  calc
    _ = sumListRat ((L.firstLayer a w).map fun p =>
        4 * (t.weight p * L.dotQ (ofInt p) v -
             t.weight p * L.dotQ (ofInt p) v * L.dotQ (ofInt p) v)) := by
      apply sumListRat_map_congr
      intro p hp
      rcases hr p (L.mem_firstLayer.mp hp).1 with h | h | h <;> rw [h] <;> grind
    _ = 0 := by
      rw [sumListRat_map_mul_left, sumListRat_map_sub, h₁, h₂, hu, hw]
      grind

/-- Only the points with coordinate one contribute to the first moment
after the cancellation of the half entries. -/
theorem one_mass (ha : L.ExternalFor a w) (hv : L.U w v)
    (hu : L.dotQ v v = 1) (hw : L.dotQ (ofInt w) v = 1) (hr : L.AxisRange (addInt a w) v) :
    sumListRat (((L.firstLayer a w).filter fun p =>
      decide (L.dotQ (ofInt p) v = 1)).map t.weight) = 1 := by
  have hhalf := t.half_mass ha hv hu hw hr
  have h₁ := t.first_moment ha (fun _ hx => L.U_orth ha.1 ha.2.1 hx hv)
  rw [layer_filter_sum] at hhalf ⊢
  calc
    _ = sumListRat ((L.firstLayer a w).map fun p =>
        t.weight p * L.dotQ (ofInt p) v -
        (1 / 2) * (if L.dotQ (ofInt p) v = 1 / 2 then t.weight p else 0)) := by
      apply sumListRat_map_congr
      intro p hp
      rcases hr p (L.mem_firstLayer.mp hp).1 with h | h | h <;> rw [h] <;> grind
    _ = 1 := by
      rw [sumListRat_map_sub, sumListRat_map_mul_left, h₁, hw, hhalf]
      grind

end LayerTest

namespace AxisProjection

variable (P : L.AxisProjection v) {A W : IntVec P.r}

/-- A part of the projected external vector lifts either to an original
part of the external vector, or to the indicated slice of the first layer. -/
private theorem external_part_iff (ha : L.ExternalFor a w) (hv : L.U w v)
    (hA : P.emb (ofInt A) = ofInt a) (hW : P.emb (ofInt W) = subRat (ofInt w) v)
    (y : IntVec P.r) :
    P.M.IsPart A y ↔ L.IsPart a (P.lift y) ∨
      (L.FirstLayer a w (P.lift y) ∧ L.dotQ (ofInt (P.lift y)) v = 1) := by
  have he := P.fixed_add_ref hA hW
  have hs := P.shortest_ref he ha.1
  have ho := (P.fixed_dot_ref hA hW).trans ha.2.1
  rw [← P.M.part_zero_layer_iff hs ho, ← P.part_ref he, P.lift_coord]
  have hdot : L.dotI (P.lift y) w = P.M.dotI y W + P.η y := by
    rw [L.dotI_comm, P.ref_dot hW, P.M.dotI_comm]
  constructor
  · rintro ⟨hp, hzero⟩
    rcases P.bit y with h | h
    · exact .inl ((L.part_zero_layer_iff ha.1 ha.2.1).mp ⟨hp, by omega⟩)
    · exact .inr ⟨⟨hp, by omega⟩, by rw [h]; rfl⟩
  · rintro (hp | ⟨⟨hp, hone⟩, hcoord⟩)
    · have hzero := L.U_orth ha.1 ha.2.1 (L.U_of_part hp) hv
      rw [P.lift_coord] at hzero
      have hη : P.η y = 0 := Rat.intCast_inj.mp hzero
      obtain ⟨hp', h0⟩ := (L.part_zero_layer_iff ha.1 ha.2.1).mpr hp
      exact ⟨hp', by omega⟩
    · have hη : P.η y = 1 := Rat.intCast_inj.mp hcoord
      exact ⟨hp, by omega⟩

theorem external_parts_perm (ha : L.ExternalFor a w) (hv : L.U w v)
    (hA : P.emb (ofInt A) = ofInt a) (hW : P.emb (ofInt W) = subRat (ofInt w) v) :
    ((P.M.partsOf A).map P.lift).Perm
      ((L.partsOf a) ++ ((L.firstLayer a w).filter fun p => decide (L.dotQ (ofInt p) v = 1))) := by
  apply (List.perm_ext_iff_of_nodup
    (nodup_map_on (P.M.partsOf_nodup A) (fun _ _ _ _ h => P.lift_inj h))
    (List.nodup_append.mpr ⟨L.partsOf_nodup _, (L.firstLayer_nodup _ _).filter _, ?_⟩)).mpr
  · intro p
    simp only [List.mem_append, List.mem_filter, List.mem_map, P.M.mem_partsOf,
      L.mem_partsOf, L.mem_firstLayer, decide_eq_true_eq]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (P.external_part_iff ha hv hA hW y).mp hy
    · intro hp
      have hc : L.dotQ (ofInt p) v = 0 ∨ L.dotQ (ofInt p) v = 1 :=
        hp.imp (fun h => L.U_orth ha.1 ha.2.1 (L.U_of_part h) hv) And.right
      obtain ⟨y, rfl⟩ := P.exists_lift_of_bit hc
      exact ⟨y, (P.external_part_iff ha hv hA hW y).mpr hp, rfl⟩
  · intro p hp q hq he
    subst q
    have := L.dotI_part_orth ha.1 ha.2.1 (L.mem_partsOf.mp hp)
    have := (L.mem_firstLayer.mp (List.mem_filter.mp hq).1).2
    omega

private theorem lifted_test (t : L.LayerTest a) (ha : L.ExternalFor a w) (hv : L.U w v)
    (hA : P.emb (ofInt A) = ofInt a) (y : IntVec P.r) :
    t.Q (ofInt (subInt a (smulInt 2 (P.lift y)))) =
      t.Q (P.emb (ofInt (subInt A (smulInt 2 y)))) := by
  have he : ofInt (subInt a (smulInt 2 (P.lift y))) =
      addRat (P.emb (ofInt (subInt A (smulInt 2 y)))) (smulRat (-2 * (P.η y : Rat)) v) := by
    rw [ofInt_sub, ofInt_sub, ofInt_smul, ofInt_smul, P.emb_sub, hA, P.emb_smul, P.lift_spec]
    funext j
    simp only [subRat, addRat, smulRat]
    grind
  rw [he]
  apply t.invariant
  intro u hu
  rw [L.dotQ_smul_left, L.dotQ_comm, L.U_orth ha.1 ha.2.1 hu hv, Rat.mul_zero]

/-- The moment on the projected face is exactly two with the original
normalization. In particular it survives even for signed layer weights. -/
theorem external_mass (t : L.LayerTest a) (ha : L.ExternalFor a w) (hv : L.U w v)
    (hr : L.AxisRange (addInt a w) v)
    (hA : P.emb (ofInt A) = ofInt a) (hW : P.emb (ofInt W) = subRat (ofInt w) v) :
    sumListRat ((P.M.shortestLifts A).map fun x =>
      P.M.ordinarySign A x * t.Q (P.emb (ofInt x))) = 2 := by
  let layer := (L.firstLayer a w).filter fun p => decide (L.dotQ (ofInt p) v = 1)
  let F : IntVec n → Rat := fun p => (2 * L.dotQ (ofInt p) v - 1) * t.weight p
  have h₀ : sumListRat ((L.partsOf a).map F) = 1 := by
    calc
      _ = sumListRat ((L.partsOf a).map fun p => -t.weight p) := by
        apply sumListRat_map_congr
        intro p hp
        have h := L.U_orth ha.1 ha.2.1 (L.U_of_part (L.mem_partsOf.mp hp)) hv
        unfold F
        rw [h]; grind
      _ = 1 := by rw [sumListRat_map_neg, t.mass_parts]; grind
  have h₁ : sumListRat (layer.map F) = 1 := by
    refine Eq.trans (sumListRat_map_congr layer ?_) (t.one_mass ha hv P.unit (P.ref_coord hW) hr)
    intro p hp
    have hc := of_decide_eq_true (List.mem_filter.mp hp).2
    unfold F
    rw [hc]; grind
  rw [P.M.layer_sum_parts]
  calc
    _ = sumListRat (((P.M.partsOf A).map P.lift).map F) := by
      rw [List.map_map]
      apply sumListRat_map_congr
      intro y _
      change _ = (2 * L.dotQ (ofInt (P.lift y)) v - 1) * t.weight (P.lift y)
      rw [P.M.ordinarySign_part, LayerTest.weight, P.lift_coord, P.lift_parity,
        P.lifted_test t ha hv hA]
      rcases P.bit y with h | h <;> rw [h] <;> grind
    _ = sumListRat (((L.partsOf a) ++ layer).map F) :=
      sumListRat_perm ((P.external_parts_perm ha hv hA hW).map F)
    _ = 2 := by rw [List.map_append, sumListRat_append, h₀, h₁]; grind

theorem external_sigma_le (ha : L.ExternalFor a w) (hv : L.U w v)
    (hr : L.AxisRange (addInt a w) v)
    (hA : P.emb (ofInt A) = ofInt a) (hW : P.emb (ofInt W) = subRat (ofInt w) v) :
    P.M.sigma A ≤ L.sigma a := by
  obtain ⟨t⟩ := L.exists_layerTest ha.left_shortest
  have hs := P.shortest_ref (P.fixed_add_ref hA hW) ha.1
  have ho := (P.fixed_dot_ref hA hW).trans ha.2.1
  have hsA := P.M.partition_sub_shortest_left hs ho
  apply P.M.twistedOrder_le_of_nonzero hsA (SignChar.trivial P.r) (P.poly_emb t.poly)
  have he := P.external_mass t ha hv hr hA hW
  simp only [twistedSign, SignChar.trivial, Rat.intCast_one, Rat.mul_one]
  rw [he]
  grind

/-- Externality and the original ordinary loss both survive projection. -/
theorem external (ha : L.ExternalFor a w) (hv : L.U w v)
    (hr : L.AxisRange (addInt a w) v)
    (hA : P.emb (ofInt A) = ofInt a) (hW : P.emb (ofInt W) = subRat (ofInt w) v) :
    P.M.ExternalFor A W ∧ P.M.loss A = L.loss a := by
  have he := P.fixed_add_ref hA hW
  have hs := P.shortest_ref he ha.1
  have ho := (P.fixed_dot_ref hA hW).trans ha.2.1
  have hmono := P.M.loss_mono hs ho
  have hu : P.M.loss (addInt A W) ≤ L.loss a := by
    rw [← ha.2.2]
    have := P.ordinary_order he ha.1 hr
    have := P.ref_norm he
    unfold loss
    omega
  have hl : L.loss a ≤ P.M.loss A := by
    have := P.external_sigma_le ha hv hr hA hW
    unfold loss
    rw [P.fixed_norm hA]
    omega
  exact ⟨⟨hs, ho, by omega⟩, by omega⟩

end AxisProjection

end FJ.Lattices.LongShadows.IntLattice
