import FJ.SetTheory.PartitionPrinciple.Forcing.Queries.InventoryFibre
import FJ.SetTheory.PartitionPrinciple.Models.SymmetricNames.ModelReadWitness

/-! The original three symmetric graph names have the specified
binary and diagram indices. The two regions pick out exactly the
wanted sets when read in a covering diagram filter. -/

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

open ProductName Ground SymmetricTree.Name Language Tokens Assemble
namespace AtParent
variable {j : labels N} {c : Bits (labels N) κ} {p : S.conditions}
    [Cuts κ] (b : AtParent S j c p) (k : Rules b.data) (A : Dictionary)
    {F : labels N → κ → Bool} {d : Cone S.conditions}

theorem names :
    (b.inventory k).first A = b.single A (b.forward k) ∧
    (b.inventory k).second A = b.single A (b.backward k) ∧
    (b.inventory k).third A = b.double (b.square k) A := ⟨rfl,rfl,rfl⟩

theorem holds :
    symmetric M (N:=N) ((b.inventory k).first A) ∧
    symmetric M (N:=N) ((b.inventory k).second A) ∧
    symmetric M (N:=N) ((b.inventory k).third A) :=
  ⟨b.one_HS _ A,b.one_HS _ A,b.two_HS _ A⟩

theorem regions (seen : d.seen b.q) (meet : ParentGraph.covered S d)
    (fi : Function.Injective F) :
    Visible.closed (b.inventory k).parents ∧
    image (unionAt (d.above b.q) (b.inventory k).parents) (reads F) = parentSet F d ∧
    image (unionAt (d.above b.q) (b.inventory k).target) (reads F) = over F d j := by
  let Y := fun i : labels N => i.1 = true
  let has := fun r : Above b.q => r.val.contains
  have cover : ∀ i, ∃ r, (d.above b.q).seen r ∧ has r i := by
    intro i
    obtain ⟨p,u,k,_,f⟩ := meet b.q seen i
    exact ⟨⟨p,k⟩,u,f⟩
  have up : Visible.closed has := fun _ _ h i u => Tile.subset h i u
  refine ⟨Visible.keep has up Y,?_,?_⟩
  · unfold parentSet
    rw [ParentGraph.side_eval true ⟨_,seen⟩]
    exact congrArg (fun s => image s (reads F)) (Visible.part_all _ has cover Y)
  unfold over
  rw [ParentGraph.graph_eval (F:=F) _ seen]
  exact Visible.family (d.above b.q) (reads F) (ProductName.injective fi)
    (fun r => r.val.Edge) j

end AtParent
end Setup
end
end DiagramStage.Construction
open DiagramStage.Construction.Setup.AtParent
#print axioms names
#print axioms holds
#print axioms regions
