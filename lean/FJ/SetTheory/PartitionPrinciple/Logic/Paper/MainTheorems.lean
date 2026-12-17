import FJ.SetTheory.PartitionPrinciple.Logic.Paper.Model
import FJ.SetTheory.PartitionPrinciple.Models.Consequences.Unconditional

/-! Both main theorems, with no cardinal arithmetic assumption in Lean's
ambient metatheory. The statement with the additional width equation and
the original parameters is proved in Logic.Paper.Consistency. -/

namespace ChoiceProofs.Logic.Paper
open DiagramStage.Construction CountableGround Event DiagramForcing
open DiagramSelection ProductName
attribute [local instance] ArraySize.first extraColumns

def mainTheory : Theory := withConclusions mainStatement

theorem readMain {V : Type 2} [Material.Language V] (a : MainModel V) :
    ∃ d : Listing V, WellFounded d.rel ∧ ACWO d.rel ∧ models d.rel mainTheory := by
  obtain ⟨s,p,z,b,w,f,t,n,c,m,_,_,_,_,r⟩ := a
  letI := s
  letI := p
  letI := z
  exact readModel b w f t n c m r.witness.partition (sat_mainStatement r)

theorem realizesMain :
    ∃ E : Relation, WellFounded E ∧ ACWO E ∧ models E mainTheory := by
  obtain ⟨V,l,a⟩ := mainTheorems
  letI := l
  obtain ⟨d,h⟩ := readMain a
  exact ⟨d.rel,h⟩

theorem mainInterpretation :
    Forcing.Interprets (extraFrame.coverBits (κ:=ArraySize.K)) extraFrame.names mainTheory := by
  apply Forcing.establish
  apply mainEvent.map
  intro e h b
  obtain ⟨d,_,_,t⟩ := readMain (h b)
  exact ⟨d,t⟩

theorem mainBelow {s : Sentence} (d : Proves mainTheory s) (c : extraFrame.C) :
    ∃ q : extraFrame.P, c ≤ mark q ∧ Forcing.Says extraFrame.run extraFrame.names s q :=
  mainInterpretation.below d c

theorem mainConsistent : Consistent mainTheory :=
  mainInterpretation.sound ⟨emptyBits _ _,Classical.choice extraFrame.initial⟩

/-- A statement in Lean's own metatheory. The forward direction already
follows there from the explicit construction. -/
theorem equiconsistent : Consistent Axiom ↔ Consistent mainTheory :=
  ⟨fun _ => mainConsistent,fun h => h.restrict fun _ p => .inl (.inl (.inl p))⟩

end ChoiceProofs.Logic.Paper

#print axioms ChoiceProofs.Logic.Paper.mainBelow
#print axioms ChoiceProofs.Logic.Paper.mainConsistent
#print axioms ChoiceProofs.Logic.Paper.equiconsistent
