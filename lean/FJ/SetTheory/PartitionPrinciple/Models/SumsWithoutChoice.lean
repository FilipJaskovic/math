import FJ.SetTheory.PartitionPrinciple.OneSort.Result
import FJ.SetTheory.PartitionPrinciple.Models.SeparationSums
import FJ.SetTheory.PartitionPrinciple.Models.SeparationChoice

/-! Corollary 2.3 in the pure membership language. Choice applied to the
set of nonempty subsets of the seed would give the forbidden selector. -/
namespace ChoiceProofs
open Material (Language Pairing Sets)
open Material.Cardinals Material.Sets

/-- Every set of nonempty sets has a choice function. -/
def AC (E : Relation) : Prop :=
  ∀ I, (∀ A, E A I → ∃ x, E x A) → ∃ f B, maps E f I B ∧ ∀ A x, edge E f A x → E x A

theorem Listing.selector {V : Type 2} [Language V] [Sets V] [Pairing V] [Base V]
    (d : Listing V) (c : AC d.rel) (S : V) : ∃ r, Selector S r := by
  obtain ⟨I,u⟩ := d.surj (cut (power S) Inh)
  have e (A : V) : A ∈ d.tag I ↔ Material.sub A S ∧ Inh A := by
    rw [u,mem_cut (fun x => x.inh),power_mem]
  have t : ∀ A, d.rel A I → ∃ x, d.rel x A := by
    intro A l
    obtain ⟨a,k⟩ := ((e _).mp l).2
    obtain ⟨j,rfl⟩ := d.surj a
    exact ⟨j,k⟩
  obtain ⟨f,_,j,w⟩ := c I t
  have m := (d.maps_iff.mp j).2
  refine ⟨_,m.unique,?_⟩
  intro A a b
  obtain ⟨i,rfl⟩ := d.surj A
  obtain ⟨x,g⟩ := m.apply ((e _).mpr ⟨a,b⟩)
  obtain ⟨k,rfl⟩ := d.surj x
  exact ⟨_,w i k (d.edge_iff.mpr g),g⟩

theorem strictListing {V : Type 2} [Material.Language V] (a : HomogeneousModel V) :
    ∃ d : Listing V, WellFounded d.rel ∧ ZF d.rel ∧ PP d.rel ∧ ACWO d.rel ∧
      FB d.rel ∧ ¬AC d.rel := by
  obtain ⟨s,k,⟨p⟩,b,w,z,u,t,h,S,_,_,n⟩ := a
  letI := s
  letI := k
  letI := p
  obtain ⟨d⟩ := Listing.existsListing z b
  exact ⟨d,d.wf w,d.zf z,d.pp u,d.choiceWO z t,d.unique h,fun c => n (d.selector c S)⟩

theorem strict :
    ∃ E : Relation, WellFounded E ∧ ZF E ∧ PP E ∧ ACWO E ∧ FB E ∧ ¬AC E := by
  obtain ⟨V,l,a⟩ := sumsWithoutChoice
  letI := l
  obtain ⟨d,h⟩ := strictListing a
  exact ⟨d.rel,h⟩

end ChoiceProofs

#print axioms ChoiceProofs.strict
