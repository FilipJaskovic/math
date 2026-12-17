import FJ.SetTheory.PartitionPrinciple.Logic.Paper.Model
import FJ.SetTheory.PartitionPrinciple.Models.Consequences.Paper

/-! The sharp width statement in §16 uses the two ground arithmetic hypotheses. -/

namespace ChoiceProofs.Logic.Paper
open DiagramStage.Construction (GroundCH)
open Material.Cardinals

/-- ZF with both schemas, PP, the two failures, choice for wellorderable
summands, comparison for those summands, and the joint existential sentence. -/
def theory : Theory := withConclusions joint

theorem includes (s : Sentence) (a : Axiom s) : theory s := .inl (.inl (.inl a))

theorem restrict (h : Consistent theory) : Consistent Axiom := h.restrict includes

theorem readTheory {V : Type 2} [Material.Language V] (a : Classified V) :
    ∃ d : Listing V, WellFounded d.rel ∧ ACWO d.rel ∧ models d.rel theory := by
  obtain ⟨s,p,z,b,w,f,t,n,c,m,o,K,W,_,_,H,_,_,_,_,_,_,_,_,r⟩ := a
  letI := s
  letI := p
  letI := z
  exact readModel b w f t n c m r.witness.partition (sat_joint r)

section
open DiagramStage.Construction CountableGround Event DiagramForcing
open DiagramSelection ProductName
variable [GroundCH]
attribute [local instance] ArraySize.first proofColumns

theorem realizesTheory (g : GroundCH.next) :
    ∃ E : Relation, WellFounded E ∧ ACWO E ∧ models E theory := by
  obtain ⟨V,l,a⟩ := powerClassification g
  letI := l
  obtain ⟨d,h⟩ := readTheory a
  exact ⟨d.rel,h⟩

/-- Validity in the symmetric interpretation, before choosing a sample. -/
theorem interpretation (g : GroundCH.next) :
    Forcing.Interprets (proofFrame.coverBits (κ:=ArraySize.K)) proofFrame.names theory := by
  apply Forcing.establish
  apply (jointEvent g).map
  intro e h b
  obtain ⟨d,_,_,t⟩ := readTheory (h b)
  exact ⟨d,t⟩

theorem below (g : GroundCH.next) {s : Sentence} (d : Proves theory s)
    (c : proofFrame.C) :
    ∃ q : proofFrame.P, c ≤ mark q ∧ Forcing.Says proofFrame.run proofFrame.names s q :=
  (interpretation g).below d c

theorem consistent (g : GroundCH.next) : Consistent theory :=
  (interpretation g).sound ⟨emptyBits _ _,Classical.choice proofFrame.initial⟩

end
end ChoiceProofs.Logic.Paper

#print axioms ChoiceProofs.Logic.Paper.below
#print axioms ChoiceProofs.Logic.Paper.consistent
#print axioms ChoiceProofs.Logic.Paper.restrict
