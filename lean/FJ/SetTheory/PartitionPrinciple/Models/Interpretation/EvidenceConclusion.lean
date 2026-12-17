import FJ.SetTheory.PartitionPrinciple.Models.Interpretation.EvidenceLocal
import FJ.SetTheory.PartitionPrinciple.Models.Interpretation.EvidenceGap
import FJ.SetTheory.PartitionPrinciple.Models.Interpretation.ModelReadInside

/-! All statements concern one model, one injective label array and
one diagram filter. Ordered lists, the tests of a quotient, the three
fibre graphs and the tests of proposed injections have their original
quantifier order. No choice of a family of witnesses in V is used. -/
namespace Material
open SymmetricTree DiagramForcing ProductName LocalClasses
open DiagramStage.Construction.Setup
open LiftedProbe (Order)
open Language Sets
universe u
variable {V : Type u} [Language V] [Sets V] [Pairing V]
    {D N κ E : Type 1} [Order D] {B H r a l : V}
namespace Evidence

variable (A : Dictionary) (F : labels N → κ → Bool) (d : Cone D)


open Assemble (OntoRows)
variable {R : Rel κ}

structure Seen (B H r : V) (R : Rel κ) : Prop where
  children : Read (A.pure (S κ) (Atomic.child F)) B
  adults : Read (A.pure (S κ) (parents F)) H
  graph : Read (typedGraph A (L κ) (L κ) R) r
  relation : OntoRows (Atomic.child F) (parents F) R

structure Tests (B : V) (R : Rel κ) : Prop where
  distinct : Function.Injective F
  tags : Tags A V
  arbitrary : lists F d B
  localTests : tables A F d B
  rows : fibres A F d V R
  proposed : conflicts A F d V

variable {A F d}

theorem Seen.family (m : Seen A F B H r R) : Family A F B H r R :=
  ⟨m.children.set,m.adults.set,m.graph.graph,m.relation⟩

theorem separation (em : Bivalent V) (m : Seen A F B H r R) (g : Tests A F d B R) :
    PP V ∧ ¬FB V := by
  have a := m.family
  have seed := seed g.arbitrary
  have loc := compare a.children g.tags g.distinct g.localTests
  have map := a.graph.parent a.children a.adults a.correct
  exact ⟨pp seed loc,failure em map.1
    (test a g.distinct g.rows) (gap a g.distinct g.proposed)⟩

end Evidence
end Material

#print axioms Material.Evidence.separation
