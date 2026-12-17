import FJ.SetTheory.PartitionPrinciple.Forcing.Ground.PowerGround
import FJ.SetTheory.PartitionPrinciple.Models.SymmetricNames.WorldPairing

/-! Closure of the original symmetric names under adjoining
the branches of a second symmetric name. -/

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

theorem merges (M N : Type 1) [Capacity M] (C : Type 1) [Action (permutations N) C] :
    (scope M N C).Merges := by
  intro ι α s x t y h k
  obtain ⟨U,u,a⟩ := fixed_of h
  obtain ⟨V,v,b⟩ := fixed_of k
  constructor
  · refine ⟨_,u.either v,?_⟩
    intro g m
    exact Shelf.join_moves (a g (fun i l => m i (.inl l))) (b g (fun i l => m i (.inr l)))
  rintro (i|j)
  · exact h.2 i
  exact k.2 j
end Families
end Setup
end
end DiagramStage.Construction
open DiagramStage.Construction.Setup.Families

#print axioms merges
