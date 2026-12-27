import FJ.Lattices.LongShadows.BlocksBasic
import FJ.Lattices.LongShadows.FacesChoose
import FJ.Lattices.LongShadows.FacesUniform

/-!
# Comparing leading lists

A leading product of forms can always be equipped with matched
representatives. A doubled unit axis has a second representative in
the other external family. Together they detect every form with a
nonzero component on the axis, even from a different leading list.
-/

namespace FJ.Lattices.LongShadows.IntLattice.Blocks

open Classical

variable {n m : Nat} {L : IntLattice n} {a b w : IntVec n}
  {v u : RatVec n} {s : List (RatVec n)}

def listed (T : L.LeadingList a b w m) := (List.finRange m).map T.f

theorem listed_nodup (T : L.LeadingList a b w m) : (listed T).Nodup :=
  nodup_map_on (List.nodup_finRange _) (fun _ _ _ _ h => T.f_inj h)

theorem product_listed (T : L.LeadingList a b w m) (x : IntVec n) :
    product L (listed T) x = finProdRat (T.s x) := by
  rw [product, listed, List.map_map, List.prod_eq_foldr]
  rfl

theorem listed_lead (T : L.LeadingList a b w m) : Lead L a w (listed T) := by
  refine ⟨by simpa [listed] using T.length_eq, ?_, ?_⟩
  · intro v hv
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv
    exact ⟨T.p i, T.p_first i, T.p_proj i⟩
  · simp only [moment, product_listed]
    exact T.moment

/-- The two external families used to select and compare signs. -/
structure Families (L : IntLattice n) (a b w : IntVec n) : Prop where
  ha : L.ExternalFor a w
  hb : L.ExternalFor b w
  hab : L.dotI a b = 0
  hs : L.IsShortest (addInt (addInt a b) w)

namespace Families

variable (F : Families L a b w)

include F

theorem swap : Families L b a w :=
  ⟨F.hb, F.ha, (L.dotI_comm b a).trans F.hab, L.layer_pair_swap F.hs⟩

theorem transfer (hv : Form L a w v) : Form L b w v := by
  obtain ⟨p, hp, rfl⟩ := hv
  obtain ⟨q, hq, _, he⟩ := hp.match_exists F.ha F.hb F.hab F.hs
  exact ⟨q, hq, he.symm⟩

theorem exists_lead : ∃ s, Lead L a w s := by
  obtain ⟨T⟩ := L.exists_leadingList F.ha F.hb F.hab F.hs
  exact ⟨listed T, listed_lead T⟩

/-- Recover indexed matched representatives, keeping the order of the list. -/
theorem representatives (hs : Lead L a w s) :
    ∃ T : L.LeadingList a b w (L.sigma w), listed T = s := by
  let f := fun i : Fin (L.sigma w) => s.get (Fin.cast hs.length_eq.symm i)
  have he : (List.finRange (L.sigma w)).map f = s := by
    apply List.ext_getElem
    · simp [hs.length_eq]
    · intro i hi hj
      simp [f, List.get_eq_getElem]
  have hform : ∀ i, Form L a w (f i) := fun i => hs.form _ (s.get_mem _)
  obtain ⟨p, hp⟩ := Classical.axiomOfChoice hform
  obtain ⟨q, hq⟩ := Classical.axiomOfChoice fun i =>
    (hp i).1.match_exists F.ha F.hb F.hab F.hs
  have hn := hs.moment_ne
  rw [← he] at hn
  refine ⟨{
    ha := F.ha
    hb := F.hb
    hab := F.hab
    hshort := F.hs
    length_eq := rfl
    p := p
    q := q
    f := f
    p_first := fun i => (hp i).1
    q_first := fun i => (hq i).1
    matched := fun i => (hq i).2.1
    p_proj := fun i => (hp i).2
    q_proj := fun i => (hq i).2.2.symm.trans (hp i).2
    moment := ?_
  }, he⟩
  simpa only [moment, product, List.prod_eq_foldr, List.map_map, Function.comp_def,
    finProdRat] using hn

theorem nodup (hs : Lead L a w s) : s.Nodup := by
  obtain ⟨T, rfl⟩ := F.representatives hs
  exact listed_nodup T

private theorem matching_orth (hu : Form L a w u) (hv : Form L a w v)
    (hunit : L.dotQ v v = 1) {z : IntVec n} (hz : ofInt z = smulRat 2 v) :
    L.dotQ u v = if u = v then 1 else 0 := by
  by_cases he : u = v
  · rw [if_pos he, he, hunit]
  rw [if_neg he]
  obtain ⟨p, hp, rfl⟩ := hu
  obtain ⟨q, hq, hproj⟩ := F.transfer hv
  let q' := subInt (addInt b z) q
  have hq' : L.FirstLayer b w q' := hq.companion F.hb hproj hunit hz
  have hproj' : L.projU w (ofInt q') = v := by
    apply L.U_ext (L.projU_mem _ _) hv.mem
    intro y hy
    rw [L.projU_dot _ hy]
    unfold q'
    rw [ofInt_sub, ofInt_add, hz, L.dotQ_sub_left, L.dotQ_add_left,
      L.U_orth F.hb.1 F.hb.2.1 (L.U_self b) hy, L.dotQ_smul_left,
      ← L.projU_dot (ofInt q) hy, hproj]
    grind
  have hzq : ∀ r, L.FirstLayer b w r → L.projU w (ofInt r) = v → L.dotI p r = 0 := by
    intro r hr hr'
    rcases hp.cross_dot hr F.ha F.hb F.hab F.hs with h | h
    · exact h
    · exact False.elim (he ((hp.projU_eq_of_match hr F.ha F.hb F.hab F.hs h).trans hr'))
  have hpb := (L.dotI_comm p b).trans (hp.dotI_external F.hb F.swap.hab F.swap.hs)
  have hpz := hzq q' hq' hproj'
  unfold q' at hpz
  rw [L.dotI_sub_right, L.dotI_add_right, hpb, hzq q hq hproj] at hpz
  have h : (L.dotI p z : Rat) = 0 := by rw [show L.dotI p z = 0 by omega]; rfl
  rw [← L.dotQ_ofInt, hz, L.dotQ_smul_right] at h
  rw [L.projU_dot _ hv.mem]
  grind

/-- Doubles from the indexed triangle theorem imply orthogonality across
all leading lists, using both representatives on the other side. -/
theorem geometry (htwo : ∀ T : L.LeadingList a b w (L.sigma w),
    ∀ i, T.H (smulInt 2 (unitInt i))) : Geometry L a w := by
  have facts : ∀ v, Active L a w v → L.dotQ v v = 1 ∧ ∃ z, ofInt z = smulRat 2 v := by
    rintro v ⟨s, hs, hv⟩
    obtain ⟨T, rfl⟩ := F.representatives hs
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv
    exact ⟨T.pivot_unit (htwo T i), _, T.pivot_twice (htwo T i)⟩
  refine ⟨F.ha, fun v hv => (facts v hv).2, ?_⟩
  intro u v hu hv
  obtain ⟨hunit, _, hz⟩ := facts v hv
  exact F.matching_orth hu hv.form hunit hz

end Families
end FJ.Lattices.LongShadows.IntLattice.Blocks
