import FJ.SetTheory.PartitionPrinciple.Models.SeparationWitness
import FJ.SetTheory.PartitionPrinciple.Models.SelectedModelTheorem

/-! The theorem stated solely with the definitions in
SeparationStatement.lean. -/
namespace ChoiceProofs

theorem separationWithWitness :
    ∃ E : Relation, WellFounded E ∧ ZF E ∧ PP E ∧ ¬FB E ∧ ACWO E ∧ Witness E := by
  obtain ⟨V,l,s,⟨p⟩,b,w,z,k,f,ac,g⟩ := DiagramStage.Construction.countermodel
  letI := l
  letI := s
  letI := p
  obtain ⟨d⟩ := Listing.existsListing z b
  exact ⟨d.rel,d.wf w,d.zf z,d.pp k,d.failure f,d.choiceWO z ac,d.witness k ac g⟩

theorem separation : Countermodel := by
  obtain ⟨E,w,z,p,f,_⟩ := separationWithWitness
  exact ⟨E,w,z,p,f⟩

end ChoiceProofs
#check ChoiceProofs.separationWithWitness
#print axioms ChoiceProofs.separationWithWitness
#check ChoiceProofs.separation
#print axioms ChoiceProofs.separation
