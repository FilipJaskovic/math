import FJ.SetTheory.PartitionPrinciple.Models.SumsWithoutChoice
import FJ.SetTheory.PartitionPrinciple.Models.SeparationWitness
import FJ.SetTheory.PartitionPrinciple.Cardinals.Basis

/-! The product formula in the introduction uses just one family and one
set A. Its conclusion is a bijection of the tagged sum with the product. -/
namespace ChoiceProofs

def ProductFormula (E : Relation) : Prop :=
  ∀ I f A X P, (∃ D, maps E f I D) →
    (∀ i U, E i I → edge E f i U → equinumerous E U A) →
    sum E I f X →
    (∀ z, E z P ↔ ∃ i x, E i I ∧ E x A ∧ ordered E z i x) →
    equinumerous E X P

open Material (Language Pairing Sets)
open Material.Cardinals Material.Sets
namespace Listing
variable {V : Type 2} [Language V] [Sets V] [Pairing V] [Base V] (d : Listing V)

theorem products (h : Material.FB V) : ProductFormula d.rel := by
  rintro I f A X P ⟨_,w⟩ t s u
  obtain ⟨g,b,e⟩ := toGraph (F:=fun _ => d.tag A) (d.tag I) (fnConst (d.tag A))
  apply d.eqsize_iff.mpr
  rw [d.product_iff.mp u,←const_total]
  refine h _ _ _ _ _ ⟨_,d.maps_iff.mp w⟩ b ?_ (d.readSum s) (sumGraph (F:=fun _ => d.tag A) (fnConst _) e)
  intro i x y v k
  obtain ⟨a,rfl⟩ := (e ..).mp k
  obtain ⟨j,rfl⟩ := d.surj i
  obtain ⟨m,rfl⟩ := d.surj x
  exact d.eqsize_iff.mp (t j m a (d.edge_iff.mpr v))

theorem noProducts {B H : V} (bad : Material.BadPartition B H) :
    ¬ProductFormula d.rel := by
  obtain ⟨r,t⟩ := BadProjection bad
  obtain ⟨f,b,e⟩ := toGraph H (fnRow B (fnEv r))
  obtain ⟨i,rfl⟩ := d.surj H
  obtain ⟨j,rfl⟩ := d.surj f
  obtain ⟨m,a⟩ := d.surj (total (d.tag i) (row B (ev r)))
  obtain ⟨n,k⟩ := d.surj (prod (d.tag i) (d.tag i))
  have l := sumGraph (fnRow B (fnEv r)) e
  rw [←a] at l
  have w : ∀ x y, d.rel x i → edge d.rel j x y → equinumerous d.rel y i := by
    intro x y z v
    apply d.eqsize_iff.mpr
    rw [((e ..).mp (d.edge_iff.mp v)).2]
    exact (t.2.2 _ z).bij
  intro p
  have c := d.eqsize_iff.mp (p i j i m n (d.family b) w (d.tagged l) (d.product_iff.mpr k))
  rw [a,k] at c
  exact bad.2.2 ((projTotal t).fwd.trans (ofBij c).fwd)

end Listing

theorem productFailure : ∃ E : Relation, WellFounded E ∧ ZF E ∧ PP E ∧
    ACWO E ∧ Witness E ∧ ¬ProductFormula E := by
  obtain ⟨V,l,s,⟨p⟩,b,w,z,u,_,c,B,H,t⟩ := DiagramStage.Construction.countermodel
  letI := l
  letI := s
  letI := p
  letI : Base V := ⟨z⟩
  obtain ⟨d⟩ := Listing.existsListing z b
  exact ⟨d.rel,d.wf w,d.zf z,d.pp u,d.choiceWO z c,d.witness u c ⟨B,H,t⟩,d.noProducts t⟩

theorem productsWithoutChoice :
    ∃ E : Relation, WellFounded E ∧ ZF E ∧ FB E ∧ ProductFormula E ∧ ¬AC E := by
  obtain ⟨V,l,s,k,⟨p⟩,b,w,z,_,_,h,S,_,_,a⟩ := sumsWithoutChoice
  letI := l
  letI := s
  letI := k
  letI := p
  obtain ⟨d⟩ := Listing.existsListing z b
  exact ⟨d.rel,d.wf w,d.zf z,d.unique h,d.products h,fun c => a (d.selector c S)⟩

end ChoiceProofs
