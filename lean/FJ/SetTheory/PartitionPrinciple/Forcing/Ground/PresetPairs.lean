import FJ.SetTheory.PartitionPrinciple.Forcing.Ground.PresetBooks
import FJ.SetTheory.PartitionPrinciple.Models.CountableGround.PlanRun
import FJ.SetTheory.PartitionPrinciple.Forcing.Ground.InventoryGround

/-! Fill one comparison task directly from the prepared input.
The list of codes in this computation is the table set of the
original ground. The clause and test data are produced together. -/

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

open CountableGround Material.Evidence Ground
variable (A : Dictionary) [Cuts κ] [FitsRows M κ] {c : Bits (labels N) κ} {p : S.conditions}

variable {x y : S.Point κ} (e : PreparedInput (Atomic.tables A x y) c p)
    (k : Rules e.both.main) (l : Rules e.both.next)

theorem description :
    Grid.Describes (grid S κ) (library S κ) A x y (Interpretation.inventory e k l) := by
  refine ⟨rfl,fun _ _ => Iff.rfl,fun _ _ _ => Iff.rfl,?_,
    ordered S κ A _,Interpretation.supported e k l⟩
  intro r i
  obtain ⟨s,u,_,_,a⟩ := S.wide r (emptyBits _ κ) (some i)
  exact ⟨s,u,a i rfl⟩

def pairTask :
    Grid.PairStep (grid S κ) (library S κ) A x y p c where
  key := e.both.b.bits
  finish := e.both.t
  tests := Alongside.binary (R:=e.both.firstRows) (R':=e.both.singleFibre) k l
  extendsK := e.starts.2
  extendsD := e.starts.1
  dense _ h b := Alongside.dense k l h b b (Bits.Extends.self _)
  codes := Table S.ground κ
  first := (e.both.main.basis e.both.same).Below
  second := (e.both.next.basis (a:=e.both.inMiddle) rfl).Below
  base := e.both.q
  data := Interpretation.inventory e k l
  old := description A e k l


/-- This specialization checks the fit of the two records. For use
across the binary extension one applies the general lemma
`Ground.Alongside.pass` to the retained parameters, including
the original list of tables. -/
theorem pairFields (v : DiagramForcing.Ample κ κ)
    (F : labels N → κ → Bool) :
    (pairTask A e k l).answers (appearances S) F := by
  intro live g
  let B := e.together (Atomic.child_sort A x y)
  obtain ⟨_,H,L,r⟩ := B.pass (F:=F) (Interpretation.keys e) k l g live v Capacity.large
  exact ⟨H,L,r,fun _ _ _ => decision _⟩

def pairFamily (h : Size M κ) (u : (library S κ).old x) (v : (library S κ).old y) :
    Grid.PairJobs (grid S κ) (library S κ) A x y :=
  fun r b =>
    let f := Classical.choice (PreparedInput.existsAt (Atomic.has_support A x y u v) h b r)
    pairTask A f (orders _) (orders _)

end Families
end Setup
end
end DiagramStage.Construction
open DiagramStage.Construction.Setup.Families

#print axioms description
#print axioms pairTask
#print axioms pairFields
#print axioms pairFamily
