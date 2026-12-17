import FJ.SetTheory.PartitionPrinciple.Models.Interpretation.EvidencePool

/-! The list search on the fixed stock is the ground construction.
The two kinds of dense tests suffice to read its alternatives. -/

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

open ProductName Ground SymmetricTree.Name Material.Evidence
namespace Selection
variable (A : Dictionary) (u : S.Point κ) (K : Type 1)
  {F : labels N → κ → Bool} {d : Cone S.conditions}

def demand : Demand N K (Marked S.ground κ) S.conditions where
  site := S.ground.has
  rule := input A (A K).code u

theorem demandList (q : S.conditions) :
    symmetric M (N:=N) ((demand A u K).list A q : S.Point κ) :=
  supportsTyped (S:=S) A _ (old_HS S.ground q)

theorem inspect [FitsRows M κ] (h : symmetric M (N:=N) u)
    (r : (atoms S.ground κ).realized (marked F d) (on F d))
    (t : ∃ p, d.seen p)
    (g : Uncovered.met u (Uncovered.numbered S κ A (A K).code) F d)
    (z : met (input A (A K).code u) F d) :
    (demand A u K).Checked A F (value F d u) (marked F d) := by
  refine ⟨actual A (A K).code u r t g,?_,fun q k =>
    test_read (z _ (.inr ⟨q,k,rfl⟩))⟩
  obtain ⟨p,y⟩ := t
  let a := Marked.bare S.ground κ p
  have l : (marked F d).seen a := ⟨fun _ _ _ b => b.elim,y⟩
  exact (test_read (z _ (.inl rfl))).hit l (dense _ (common_support A (A K).code u h) a)

end Selection
end Setup
end
end DiagramStage.Construction
open DiagramStage.Construction.Setup.Selection
#print axioms demandList
#print axioms inspect
