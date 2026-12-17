import FJ.SetTheory.PartitionPrinciple.Forcing.Ground.PresetPairs
import FJ.SetTheory.PartitionPrinciple.Forcing.Ground.RosterFibreGround

/-! Build the analogous lists for the parents. The three output
graphs are the ones constructed in the ground and the tests use
the very same choice of rules and comparison data. -/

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

variable {j : labels N} (b : AtParent S j c p) (k : Rules b.data)

def parentTask :
    Grid.ParentStep (grid S κ) (library S κ) A (ParentGraph.roster S) j p c where
  key := b.a.bits
  finish := b.q
  tests := b.binary k
  extendsK := by change c.Extends b.a.bits; rw [b.bits]; exact Bits.Extends.self _
  extendsD := b.later
  dense _ h u := b.dense k h u u (Bits.Extends.self _)
  codes := b.marks.Below
  data := b.inventory k
  area := b.region k
  forward := (b.holds k A).1
  backward := (b.holds k A).2.1
  square := (b.holds k A).2.2

/-- For the stage change use the general statement
`Ground.Rules.collect` on the fixed parameters. -/
theorem parentFields (v : DiagramForcing.Ample κ κ)
    (F : labels N → κ → Bool) :
    (parentTask A b k).answers F := by
  intro live g
  obtain ⟨a,w,i⟩ := b.witnessed
  obtain ⟨x,y⟩ := b.exact
  exact (k.collect b.rows (a:=b.a) rfl (two M) b.sphere two_inj a w i x y
    (F:=F) g live v Capacity.large).2

def parentFamily (h : Size M κ) (side : j.1 = true) :
    Grid.ParentJobs (grid S κ) (library S κ) A (ParentGraph.roster S) j :=
  fun r d =>
    let f := Classical.choice (S.prepareParent side h d r)
    parentTask A f (orders _)

end Families
end Setup
end
end DiagramStage.Construction
open DiagramStage.Construction.Setup.Families

#print axioms parentTask
#print axioms parentFields
#print axioms parentFamily
