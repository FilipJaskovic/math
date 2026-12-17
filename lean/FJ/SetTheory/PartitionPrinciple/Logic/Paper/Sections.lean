import FJ.SetTheory.PartitionPrinciple.Logic.Paper.Partition
import FJ.SetTheory.PartitionPrinciple.Cardinals.Projection

/-! Sections of the original fibres and the wellorderable parent images in §4. -/

namespace ChoiceProofs.Logic.Paper
open SymmetricTree.Shelf (push)
open Material (Language Pairing Sets)
open Material.Language Material.Sets
open Formula
variable {V : Type 2} [Language V] {n : Nat} {v : Fin n → V}

open Material.Cardinals
variable [Sets V] [Pairing V]

def hasSection (B r R : Fin n) : Formula n :=
  .ex (.and (functionGraph v0 R.succ B.succ)
    (.all ((mem v0 (up2 R)).imp
      (.ex (.and (entry v2 v1 v0) (entry (up3 r) v0 v1))))))

def graphImage (r D Y : Fin n) : Formula n :=
  .all ((mem v0 Y.succ).iff (.ex (.and (mem v0 (up2 D)) (entry (up2 r) v0 v1))))

variable [Base V]

theorem sat_hasSection (B r R : Fin n) : Sat (hasSection B r R) v ↔
    HasSection (v B) (v r) (v R) := by
  simp only [hasSection,sat_ex,sat_and,sat_graph,sat_all,sat_imp,sat_mem,sat_entry,
    v2,v1,v0,up3,up2,zeroAt,entryAt]
  constructor
  · rintro ⟨g,⟨t,m⟩,f⟩
    refine ⟨g,t,m,fun i b => ?_⟩
    obtain ⟨y,k,e⟩ := f i b
    rwa [value m.unique k]
  rintro ⟨g,t,m,f⟩
  exact ⟨g,⟨t,m⟩,fun i b => ⟨_,app m b,f i b⟩⟩

theorem sat_image_of_map {B H : V} {r D Y : Fin n}
    (f : Material.Maps (Material.el B) (Material.el H) (v r))
    (a : Material.sub (v D) B) (e : v Y = image (v D) (ev (v r))) :
    Sat (graphImage r D Y) v := by
  simp only [graphImage,sat_all,sat_iff,sat_ex,sat_and,sat_mem,sat_entry,
    v1,v0,up2,zeroAt,entryAt,e,mem_image (fnEv (v r))]
  intro y
  constructor
  · rintro ⟨x,t,rfl⟩
    exact ⟨x,t,app f (a x t)⟩
  rintro ⟨x,t,g⟩
  exact ⟨x,t,(value f.unique g).symm⟩

def smallImages (B H r : Fin n) : Formula n :=
  .all ((wellord v0).imp (.all ((subset v0 (up2 B)).imp
    ((withinProduct v0 v1 (up2 H)).imp
      (.ex (.and (graphImage (up3 r) v1 v0) (wellord v0)))))))

def sectionCriterion (B H r : Fin n) : Formula n :=
  .all ((subset v0 H.succ).imp ((hasSection B.succ r.succ v0).iff (wellord v0)))

theorem sat_smallImages {B H r : Fin n} (p : ProjectionLaws (v B) (v H) (v r)) :
    Sat (smallImages B H r) v := by
  simp only [smallImages,sat_all,sat_imp,sat_ex,sat_wellord,sat_subset,sat_within,sat_and,
    v1,v0,up2,zeroAt,entryAt]
  intro A a D d f
  exact ⟨_,sat_image_of_map p.projects.1 d rfl,p.smallImages a d f⟩

theorem sat_sectionCriterion {B H r : Fin n} (p : ProjectionLaws (v B) (v H) (v r)) :
    Sat (sectionCriterion B H r) v := by
  simp only [sectionCriterion,sat_all,sat_imp,sat_subset,sat_iff,sat_hasSection,sat_wellord,
    v0,zeroAt,entryAt]
  exact p.sections

def fullFibres (B H r : Fin n) : Formula n :=
  .and (functionGraph r B H) (.and (surjective r H) (.all ((mem v0 H.succ).imp
    (.ex (.and (fibre (up2 r) v1 v0) (.and (sameSize v0 (up2 H)) (.neg (wellord v0))))))))

theorem sat_fullFibres {B H r : Fin n} (p : ProjectionLaws (v B) (v H) (v r)) :
    Sat (fullFibres B H r) v := by
  simp only [fullFibres,sat_and,sat_graph,sat_onto,sat_all,sat_imp,sat_mem,sat_ex,sat_fibre,
    sat_same,sat_neg,sat_wellord,v1,v0,up2,zeroAt,entryAt]
  obtain ⟨m,a,k⟩ := p.projects
  refine ⟨⟨p.graph,m⟩,a,fun i h => ⟨row (v B) (ev (v r)) i,?_,k i h,p.fibres i h⟩⟩
  intro x
  rw [mem_row (fnEv (v r))]
  exact ⟨fun ⟨u,c⟩ => c ▸ app m u,fun z => ⟨m.src z,value m.unique z⟩⟩

def projection (B H : Fin n) : Formula n :=
  .and (.neg (wellord H)) (.ex (.and (fullFibres B.succ H.succ v0)
    (.and (smallImages B.succ H.succ v0) (sectionCriterion B.succ H.succ v0))))

theorem sat_projection {B H : Fin n} (p : ∃ r, ProjectionLaws (v B) (v H) r) :
    Sat (projection B H) v := by
  obtain ⟨r,a⟩ := p
  refine (sat_and _ _).mpr ⟨(sat_neg _).mpr (fun t => a.unordered ((sat_wellord _).mp t)),
    (sat_ex _).mpr ⟨r,(sat_and _ _).mpr ⟨sat_fullFibres a,
      (sat_and _ _).mpr ⟨sat_smallImages a,sat_sectionCriterion a⟩⟩⟩⟩

end ChoiceProofs.Logic.Paper
