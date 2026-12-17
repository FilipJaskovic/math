import FJ.SetTheory.PartitionPrinciple.Models.Interpretation.EvidenceBook
import FJ.SetTheory.PartitionPrinciple.Models.Interpretation.EvidenceGap

/-! In the ground the group and the set of pages give precisely
the names specified in the fixed register. For the conflict test,
only the first three positions of a parent list are read. -/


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
open Material.Evidence (Book Point Trial Triples)
namespace Page
variable {ι : Type 1} (x : ι → Name (S.Forcing κ)) (A : Dictionary)

omit [Capacity M] in
def book : Book S.conditions N κ (Page x) ι (permutations N) x where
  place e g := g • e.place
  key e g := g • e.index
  item e g := move g (x e.member)
  child e g := (e.child g).1
  same e _ _ _ u v h := e.same_output u v h

omit [Capacity M] in
theorem book_eq : (book x).register A = register A x := rfl

theorem ready (h : ∀ i, symmetric M (N:=N) (x i)) :
    symmetric M (N:=N) ((book x).register A) ∧
    ∀ i p, ∃ t, p ≤ t ∧ (book x).reached i t := by
  refine ⟨register_sym A h,?_⟩
  intro i p
  obtain ⟨t,k,e,rfl,rfl⟩ := dense h i p
  exact ⟨_,k,e,1,Action.ident e.place,by dsimp only [book]; rw [move_one]⟩
end Page

namespace SumTest
open Uncovered
variable (u : S.Point κ) (A : Dictionary) {F : labels N → κ → Bool} {d : Cone S.conditions}

def triples (N : Type 1) : Triples N (ULift.{1} Nat → labels N) where
  tag x := x ⟨0⟩
  left x := x ⟨1⟩
  right x := x ⟨2⟩
  ok x := ∀ i, (x i).1 = true
  full a b c h k l := by
    let x : ULift.{1} Nat → labels N
      | ⟨0⟩ => a
      | ⟨1⟩ => b
      | _ => c
    refine ⟨x,?_,rfl,rfl,rfl⟩
    rintro ⟨_|_|_⟩
    · exact h
    · exact k
    · exact l

theorem reads (r : (atoms S.ground κ).realized (marked F d) (on F d))
    (t : ∃ p, d.seen p) (g : met u (testPoint S κ A) F d)
    (y : check F d (conflict u A)) :
    Trial A F d (triples N) (decisions u (testPoint S κ A) PUnit.unit) mark (val (on F d) u) := by
  constructor
  · intro v w a b
    obtain ⟨s,_,l,k⟩ := (marked (J:=S.ground) F d).common v w a b
    exact ⟨s,l,k⟩
  · exact query u A r t g PUnit.unit
  obtain ⟨s,l,⟨_,x,i,j,a,b,h⟩ | ⟨i,c,f⟩⟩ := y
  · exact ⟨s,l,.inl ⟨x,i,j,a,b,h⟩⟩
  exact ⟨s,l,.inr ⟨i,c,fun b e => f b e PUnit.unit⟩⟩

end SumTest
end Setup
end
end DiagramStage.Construction
open DiagramStage.Construction.Setup
#print axioms Page.ready
#print axioms SumTest.reads
