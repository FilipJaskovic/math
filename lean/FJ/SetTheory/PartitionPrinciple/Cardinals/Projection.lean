import FJ.SetTheory.PartitionPrinciple.Cardinals.ParentImages
import FJ.SetTheory.PartitionPrinciple.Cardinals.Recode

/-! The one projection transported in §17, including the image bound and
the exact criterion for a family of its fibres to have a section. -/

namespace Material.Cardinals
open Language Sets
noncomputable section
universe u
variable {V : Type u} [Language V] [Sets V] [Base V]

variable {B H X Y r : V}

structure ProjectionLaws (B H r : V) : Prop where
  graph : sub r (B ⊗ H)
  projects : Projects B H r
  unordered : ¬WO H
  fibres : ∀ y, y ∈ H → ¬WO (row B (ev r) y)
  smallImages : ParentBound B H r
  bounded : BoundedParents B H r
  sections : ∀ R, sub R H → (HasSection B r R ↔ WO R)

theorem recodeProjection (a : Basis B H) (p : Projects B H r) (u : ParentBound B H r)
    (j : X ≈ₛ B) (t : H ≈ₛ Y) : ∃ s, ProjectionLaws X Y s := by
  obtain ⟨f,_,k,c⟩ := j.bij
  obtain ⟨g,_,m,l⟩ := t.bij
  let F x := ev g (ev r (ev f x))
  have d : Fn F := fun x => fnEv g (fnEv r (fnEv f x))
  obtain ⟨s,b,v,w⟩ := into (A:=X) (B:=Y) d
    (fun n => at_val m.toMaps (at_val p.1 (at_val k.toMaps n)))
  have eq (x) (h : x ∈ X) : ev s x = F x := ((w ..).mp (app v h)).2
  have pr : Projects X Y s := by
    refine ⟨v,?_,?_⟩
    · intro y h
      obtain ⟨i,z⟩ := l _ h
      obtain ⟨y,q⟩ := p.2.1 _ (m.src z)
      obtain ⟨x,o⟩ := c _ (p.1.src q)
      exact ⟨x,(w ..).mpr ⟨k.src o,by
        simp only [F,value k.unique o,value p.1.unique q,value m.unique z]⟩⟩
    intro y h
    obtain ⟨i,z⟩ := l _ h
    have row_eq : row X (ev s) y = row X (fun x => ev r (ev f x)) i := by
      apply Sets.ext
      intro x
      rw [mem_row (fnEv s),mem_row (F:=fun x => ev r (ev f x)) (fun a => fnEv r (fnEv f a))]
      constructor
      · rintro ⟨q,n⟩
        exact ⟨q,cancel m (at_val p.1 (at_val k.toMaps q)) (m.src z)
          ((eq _ q).symm.trans (n.trans (value m.unique z).symm))⟩
      rintro ⟨q,n⟩
      exact ⟨q,by rw [eq _ q]; unfold F; rw [n,value m.unique z]⟩
    rw [row_eq]
    exact (rowEquiv (F:=fun x => ev r (ev f x)) (fun a => fnEv r (fnEv f a)) (fnEv r) k c (fun _ _ => rfl) i).trans
      ((p.2.2 _ (m.src z)).trans t)
  have bound : ParentBound X Y s := by
    intro A D o h i
    have z := u o (subImage (fnEv f) (fun _ n => at_val k.toMaps (h _ n)))
      ((imageLe a.pp (fnEv f) D).trans (i.trans (prodLe (le_refl _) t.bwd)))
    apply (z.image (fnEv g)).subset
    intro y e
    obtain ⟨x,q,rfl⟩ := (mem_image (fnEv s)).mp e
    exact (mem_image (fnEv g)).mpr ⟨_,(mem_image (fnEv r)).mpr
      ⟨_,(mem_image (fnEv f)).mpr ⟨x,q,rfl⟩,rfl⟩,eq x (h _ q)⟩
  have basis := (a.transport j).rename t
  exact ⟨s,b,pr,basis.nw,fun y h wo => basis.nw (wo.down (pr.2.2 y h).bwd),
    bound,bound.partial a.pp,fun _ h => bound.sections basis v pr.2.1 h⟩

#print axioms recodeProjection

end
end Material.Cardinals
