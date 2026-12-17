import FJ.SetTheory.PartitionPrinciple.Forcing.Ground.PresetGrid
import FJ.SetTheory.PartitionPrinciple.Forcing.SeedInterpretation

/-! In the original ground, the register and demand clauses,
all the guards, and all the tests against a proposed graph are
supplied by the actual setup. No smallness of the set of dense
tests is needed here. -/

namespace DiagramStage.Construction
open LiftedProbe (Order)
open HorizontalProbe (Monoid)
open DiagramStage.System (source endpt root)
open DiagramForcing DiagramSelection LocalClasses
open Ground (Above)
noncomputable section

variable {M N κ : Type 1} [Index M] [Capacity M]


open SymmetricTree Tree
namespace Setup
variable {S : Setup M N} {C : Type 1} [Action (permutations N) C]

open ProductName SymmetricTree.Name
namespace Families

open CountableGround Material.Evidence
variable (S : Setup M N) (κ : Type 1) [FitsRows M κ]

variable (A : Dictionary)

omit [FitsRows M κ] in
theorem ordered (E : Type 1) : oldOrder A (library S κ).old E := by
  obtain ⟨o⟩ := Ground.wellorderGround E
  exact ⟨o,constantSym _,constantSym _⟩

theorem demands (E : Type 1) :
    Grid.requested (grid S κ) (checks S κ) (library S κ) A E := by
  intro u h
  refine ⟨S.conditions,Selection.demand A u E,?_,fun _ _ => decision _,
    fun _ _ _ => Iff.rfl,fun q => ⟨ordered S κ A _,Selection.demandList A u E q⟩⟩
  intro p
  exact Selection.dense _ (Selection.common_support A (A E).code u h) p p Order.rfl

theorem books :
    Grid.registered (grid S κ) (checks S κ) (library S κ) A (appearances S) := by
  intro u h
  cases u with | node ι s x =>
    obtain ⟨l,e⟩ := Page.ready x A ((library S κ).below h)
    exact ⟨A,Page x,ι,permutations N,x,s,Page.book x,rfl,rfl,l,ordered S κ A _,
      e,demands S κ A _⟩

theorem conflicts :
    Grid.conflictsListed (grid S κ) (checks S κ) (library S κ) A := by
  intro u h
  refine ⟨_,SumTest.triples N,?_⟩
  intro p
  obtain ⟨t,r,k⟩ := SumTest.dense u A h p p Order.rfl
  refine ⟨t,r,?_⟩
  rcases k with ⟨_,x,i,j,b,c,w⟩ | ⟨i,y,e⟩
  · exact .inl ⟨x,i,j,b,c,w⟩
  exact .inr ⟨i,y,fun z m => e z m PUnit.unit⟩

theorem original :
    Grid.Fixed (grid S κ) (checks S κ) (library S κ) A (ParentGraph.roster S)
      (appearances S) := by
  obtain ⟨q⟩ := inhabited S
  obtain ⟨z,r,k⟩ := ParentGraph.fixed (κ:=κ) A q
  exact ⟨basic S κ,included S κ A,constantSym _,fun _ => constantSym _,z,r,
    fun i p => k i p p Order.rfl,books S κ A,conflicts S κ A⟩

end Families
end Setup
end
end DiagramStage.Construction
open DiagramStage.Construction.Setup.Families

#print axioms original
