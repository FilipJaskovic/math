import FJ.SetTheory.PartitionPrinciple.Models.Interpretation.WorldCollection
import FJ.SetTheory.PartitionPrinciple.Forcing.Ground.TermSupport

/-! Given a ground set of possible witnesses, add all their
translates. This gives a single hereditarily symmetric name.
For Collection the original list is indexed by pairs consisting
of a branch and a marked condition. -/

namespace DiagramStage.Construction
open LiftedProbe (Order)
open HorizontalProbe (Monoid)
open DiagramStage.System (source endpt root)
open DiagramForcing DiagramSelection LocalClasses
open Ground (Above)
noncomputable section

variable {M N κ : Type 1} [Capacity M]


open SymmetricTree Tree
namespace Setup
variable {C : Type 1} [Action (permutations N) C]

open ProductName SymmetricTree.Name
namespace Families

open SymmetricTree.Shelf (Old Expr Ask push)
variable {n : Nat}

variable {ι P : Type 1} [Order P]

def turn (x : (scope M N C).Old) (g : permutations N) : (scope M N C).Old :=
  ⟨move g x.val,translated g x.property⟩

theorem circulate (x : ι → (scope M N C).Old) :
    symmetric M (N:=N)
      (Name.all (fun j : ι × permutations N => (turn (x j.1) j.2).val)) := by
  constructor
  · apply trivialFix
    intro g
    apply matching.mpr
    constructor
    · rintro ⟨i,l⟩
      refine ⟨(i,g*l),rfl,?_⟩
      change move g (move l (x i).val) ≈ₜ move (g*l) (x i).val
      rw [move_mul]
    rintro ⟨i,l⟩
    refine ⟨(i,Inv.inv g * l),rfl,?_⟩
    change move g (move (Inv.inv g * l) (x i).val) ≈ₜ move l (x i).val
    rw [move_mul,move_undo]
  exact fun j => (turn (x j.1) j.2).property

omit [Order P] in
/-- Bound one set-sized family of witness requests by adding the
translates of one choice for each successful request. -/
theorem witnessList (admit : ι → P → (scope M N C).Old → Prop) :
    ∃ (J : Type 1) (u : J → (scope M N C).Old),
      (scope M N C).old (Name.all (fun j => (u j).val)) ∧
      ∀ i p, (∃ y, admit i p y) → ∃ j, admit i p (u j) := by
  let test (i : ι × P) := admit i.1 i.2
  let U := {i : ι × P // ∃ v, test i v}
  let y : U → (scope M N C).Old := fun j => Classical.choose j.property
  refine ⟨U × permutations N,fun j => turn (y j.1) j.2,circulate y,?_⟩
  intro i t l
  let j : U := ⟨(i,t),l⟩
  have b : turn (y j) 1 = y j := Subtype.ext (move_one _)
  refine ⟨(j,1),?_⟩
  change test j.val (turn (y j) 1)
  rw [b]
  exact Classical.choose_spec j.property

theorem supplies (R : SymmetricTree.Basis P C) :
    (scope M N C).Supply R := by
  intro ι s x h f
  exact witnessList (fun i p v =>
    f.force R (Shelf.twoArgs ⟨x i,(scope M N C).below h i⟩ v) p)
end Families
end Setup
end
end DiagramStage.Construction
open DiagramStage.Construction.Setup.Families

#print axioms supplies
