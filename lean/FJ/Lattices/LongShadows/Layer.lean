import FJ.Lattices.LongShadows.LayerColors

/-!
# First layers of three external parts

The geometric matches give a common coloring with one unit of signed
weight per color in each family. After restricting two of the families,
the color of a point still determines its projection to the original
span. Hence a complete list of distinct colors recovers the part itself.
-/

namespace FJ.Lattices.LongShadows.IntLattice

open Classical

variable {n : Nat} {L : IntLattice n}
variable {a b c w z p q : IntVec n}

/-- Three external parts in a single orthogonal partition. -/
structure LayerTriple (L : IntLattice n) (a b c w : IntVec n) : Prop where
  ha : L.ExternalFor a w
  hb : L.ExternalFor b w
  hc : L.ExternalFor c w
  hab : L.dotI a b = 0
  hac : L.dotI a c = 0
  hbc : L.dotI b c = 0
  hs : L.IsShortest (addInt (addInt a b) (addInt c w))

private theorem LayerTest.neighbor_mass (t : L.LayerTest a)
    (ha : L.ExternalFor a w) (hb : L.ExternalFor b w) (hab : L.dotI a b = 0)
    (hs : L.IsShortest (addInt (addInt a b) w)) {R : IntVec n → IntVec n → Prop}
    (hR : ∀ p q, R p q ↔ L.dotI p q = 1) :
    NeighborMass (L.firstLayer a w) (L.firstLayer b w) t.weight R := by
  intro q hq
  refine Eq.trans (sumListRat_map_congr _ ?_) (t.match_mass (L.mem_firstLayer.mp hq) ha hb hab hs)
  intro p _
  by_cases h : L.dotI p q = 1 <;> simp [hR, h]

namespace LayerTriple

variable (T : L.LayerTriple a b c w)

include T in
theorem swapBC : L.LayerTriple a c b w := by
  refine ⟨T.ha, T.hc, T.hb, T.hac, T.hab, (L.dotI_comm _ _).trans T.hbc, ?_⟩
  rw [show addInt (addInt a c) (addInt b w) = addInt (addInt a b) (addInt c w) by
    funext j; simp only [addInt]; omega]
  exact T.hs

include T in
theorem cycle : L.LayerTriple b c a w := by
  refine ⟨T.hb, T.hc, T.ha, T.hbc, (L.dotI_comm _ _).trans T.hab, (L.dotI_comm _ _).trans T.hac, ?_⟩
  rw [show addInt (addInt b c) (addInt a w) = addInt (addInt a b) (addInt c w) by
    funext j; simp only [addInt]; omega]
  exact T.hs

include T in
theorem pair_shortest : L.IsShortest (addInt (addInt a b) w) := by
  have h : L.dotI (addInt a b) (addInt c w) = 0 := by
    rw [L.dotI_add_left, L.dotI_add_right, L.dotI_add_right, T.hac, T.ha.2.1, T.hbc, T.hb.2.1]; rfl
  have hw : L.IsPart (addInt c w) w := L.part_lift_right T.hc.1 T.hc.2.1 rfl
  exact L.restrict_shortest T.hs h hw

/-- The matching rule and its signed weights give the data of the coloring lemma. -/
noncomputable def triangle (ta : L.LayerTest a) (tb : L.LayerTest b) (tc : L.LayerTest c) :
    MatchTriangle (IntVec n) (IntVec n) (IntVec n) where
  X := L.firstLayer a w
  Y := L.firstLayer b w
  Z := L.firstLayer c w
  f := ta.weight
  g := tb.weight
  h := tc.weight
  xy := fun p q => L.dotI p q = 1
  xz := fun p r => L.dotI p r = 1
  yz := fun q r => L.dotI q r = 1
  mxy := ta.neighbor_mass T.ha T.hb T.hab T.pair_shortest (fun _ _ => Iff.rfl)
  myx := tb.neighbor_mass T.hb T.ha ((L.dotI_comm _ _).trans T.hab) (L.layer_pair_swap T.pair_shortest)
    (fun p q => by rw [L.dotI_comm p q])
  mxz := ta.neighbor_mass T.ha T.hc T.hac T.swapBC.pair_shortest (fun _ _ => Iff.rfl)
  mzx := tc.neighbor_mass T.hc T.ha ((L.dotI_comm _ _).trans T.hac)
    (L.layer_pair_swap T.swapBC.pair_shortest) (fun p q => by rw [L.dotI_comm p q])
  myz := tb.neighbor_mass T.hb T.hc T.hbc T.cycle.pair_shortest (fun _ _ => Iff.rfl)
  mzy := tc.neighbor_mass T.hc T.hb ((L.dotI_comm _ _).trans T.hbc)
    (L.layer_pair_swap T.cycle.pair_shortest) (fun p q => by rw [L.dotI_comm p q])
  agreeXY := by
    intro p hp q hq r hr hm
    rw [(L.mem_firstLayer.mp hp).third_dot (L.mem_firstLayer.mp hq) (L.mem_firstLayer.mp hr)
      T.ha T.hb T.hab T.pair_shortest hm T.hac T.hbc T.hs]
  agreeXZ := by
    intro p hp q hq r hr hm
    rw [(L.mem_firstLayer.mp hp).third_dot (L.mem_firstLayer.mp hr) (L.mem_firstLayer.mp hq)
      T.ha T.hc T.hac T.swapBC.pair_shortest hm T.hab T.swapBC.hbc T.swapBC.hs, L.dotI_comm r q]

/-- The common palette contains exactly the norm of the remaining part many colors. -/
theorem colors_length (ta : L.LayerTest a) (tb : L.LayerTest b) (tc : L.LayerTest c) :
    (T.triangle ta tb tc).colors.length = L.normNat w := by
  apply Rat.natCast_inj.mp
  exact (T.triangle ta tb tc).colors_length.trans (ta.first_mass T.ha)

/-- A common color determines the form on any larger compatible span. -/
theorem projU_eq_of_color {ta : L.LayerTest a} {tb : L.LayerTest b} {tc : L.LayerTest c}
    (hp : L.FirstLayer a w p) (hq : L.FirstLayer a w q)
    (he : (T.triangle ta tb tc).colorX p = (T.triangle ta tb tc).colorX q)
    (haz : L.dotI a z = 0) (hbz : L.dotI b z = 0) (hsz : L.IsShortest (addInt (addInt a b) z)) :
    L.projU z (ofInt p) = L.projU z (ofInt q) := by
  obtain ⟨r, hr, hpr, hqr⟩ := (T.triangle ta tb tc).common_match
    (L.mem_firstLayer.mpr hp) (L.mem_firstLayer.mpr hq) he
  have hr' : L.FirstLayer b w r := L.mem_firstLayer.mp hr
  apply L.projU_eq_iff.mpr
  intro u hu
  exact (hp.agree_on_remainder hr' T.ha T.hb T.hab T.pair_shortest hpr haz hbz hsz hu).trans
    (hq.agree_on_remainder hr' T.ha T.hb T.hab T.pair_shortest hqr haz hbz hsz hu).symm

/-- A face retaining the full complementary loss provides a third external part. -/
theorem of_restriction (ha : L.ExternalFor a w) (hb : L.ExternalFor b w) (hab : L.dotI a b = 0)
    (hs : L.IsShortest (addInt (addInt a b) w)) (hz : L.IsPart w z)
    (hc : L.ExternalFor (subInt w z) z) : L.LayerTriple a b (subInt w z) z := by
  have hcomp := L.isPart_complement hz
  refine ⟨ha.of_part hz, hb.of_part hz, hc, hab, L.dotI_orth_part ha.1 ha.2.1 hcomp,
    L.dotI_orth_part hb.1 hb.2.1 hcomp, ?_⟩
  rwa [show addInt (subInt w z) z = w by funext i; simp [addInt, subInt]]

end LayerTriple

/-- Distinct projected first-layer representatives of the correct cardinality
recover the scalar product with the restricted part on the entire original span. -/
theorem layer_representatives (L : IntLattice n)
    (ha : L.ExternalFor a w) (hb : L.ExternalFor b w) (hab : L.dotI a b = 0)
    (hs : L.IsShortest (addInt (addInt a b) w)) (hz : L.IsPart w z)
    (hc : L.ExternalFor (subInt w z) z) {α : Type} (I : List α) (hnd : I.Nodup)
    (hsize : I.length = L.normNat z) (p : α → IntVec n) (hp : ∀ i ∈ I, L.FirstLayer a z (p i))
    (hdist : ∀ i ∈ I, ∀ j ∈ I, L.projU w (ofInt (p i)) = L.projU w (ofInt (p j)) → i = j)
    {v : RatVec n} (hv : L.U w v) :
    sumListRat (I.map fun i => L.dotQ (ofInt (p i)) v) = L.dotQ (ofInt z) v := by
  have T := LayerTriple.of_restriction ha hb hab hs hz hc
  obtain ⟨ta⟩ := L.exists_layerTest ha.left_shortest
  obtain ⟨tb⟩ := L.exists_layerTest hb.left_shortest
  obtain ⟨tc⟩ := L.exists_layerTest hc.left_shortest
  have he := hsize.trans (T.colors_length ta tb tc).symm
  have hmoment := ta.first_moment T.ha (v := v) (fun _ hu => L.U_orth ha.1 ha.2.1 hu hv)
  refine Eq.trans ((T.triangle ta tb tc).sum_representatives I hnd he p
    (fun i hi => L.mem_firstLayer.mpr (hp i hi)) ?_ (fun x => L.dotQ (ofInt x) v) ?_) hmoment
  · intro i hi j hj h
    exact hdist i hi j hj (T.projU_eq_of_color (hp i hi) (hp j hj) h ha.2.1 hb.2.1 hs)
  · intro x hx y hy h
    have hproj := T.projU_eq_of_color (L.mem_firstLayer.mp hx) (L.mem_firstLayer.mp hy)
      h ha.2.1 hb.2.1 hs
    exact L.projU_eq_iff.mp hproj v hv

end FJ.Lattices.LongShadows.IntLattice
