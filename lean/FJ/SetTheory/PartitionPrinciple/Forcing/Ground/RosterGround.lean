import FJ.SetTheory.PartitionPrinciple.Models.Interpretation.EvidenceParents

/-! The roster and its two ordinary names are fixed before
either generic is used. The coverage tests are dense. -/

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

open ProductName Material.Evidence
namespace ParentGraph

omit [Capacity M] in
def roster (S : Setup M N) : Roster S.conditions N where
  edge p := p.Edge
  later h t := t.later h
  single u v := u.single v
  types u := ⟨u.child,u.parent⟩

omit [Capacity M] in
theorem active {p : S.conditions} {i : labels N} (z : p.Full) (u : p.contains i) :
    (roster S).covers i p := by
  obtain ⟨x,v⟩ := u
  cases x with
  | inr f =>
    obtain ⟨j,h⟩ := (p.positions (.inl (root f))).mp trivial
    exact .inl ⟨j,f,v,h⟩
  | inl e =>
    obtain ⟨f,_,a⟩ := System.idAt (P:=S.D.A.P) e
    obtain ⟨j,b⟩ := (p.positions (.inr f)).mp (Tile.freeSlot z _)
    exact .inr ⟨j,f,b,a.symm ▸ v⟩

theorem fixed (A : Dictionary) (q : S.conditions) :
    (∀ b, symmetric M (N:=N) (Roster.side A b : S.Point κ)) ∧
    symmetric M (N:=N) ((roster S).graph A : S.Point κ) ∧
    ∀ i t, DenseHere t ((roster S).covers i) := by
  have all : ∀ i, ∃ p : S.conditions, p.contains i := by
    intro i
    obtain ⟨p,_,_,l⟩ := dense S i q q Order.rfl
    exact ⟨_,l⟩
  refine ⟨side_HS q all A,graph_HS q all A,?_⟩
  intro i t v h
  obtain ⟨p,a,e,f⟩ := dense S i t v h
  exact ⟨p,a,active e f⟩

end ParentGraph
end Setup
end
end DiagramStage.Construction
#print axioms DiagramStage.Construction.Setup.ParentGraph.fixed
