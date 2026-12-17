import FJ.SetTheory.PartitionPrinciple.Models.Wide.ReadRows
import FJ.SetTheory.PartitionPrinciple.Models.Full.Receives

/-! Transfer an open comparison to the selected material universe.
The graph has the original diagram as support. All binary and diagram
decisions used to evaluate it occur at retained coordinates. -/
namespace DiagramStage.Construction
open LiftedProbe (Order)
open HorizontalProbe (Monoid)
open DiagramStage.System (source endpt root)
open DiagramForcing DiagramSelection LocalClasses
open Ground (Above)
noncomputable section

variable [ArraySize] {μ N : Type 1} [Index μ] [Columns μ]

open CountableGround.Closure
namespace Setup
variable {S : Setup μ N}
namespace Suborder

namespace Frame
variable {R : Frame S}


open CountableGround Event SymmetricTree Tree Name Event.Stage
open ProductName SymmetricTree.Stock
variable {e : State R.D R.I} {p q : R.D} {i j : R.I}


open Ground Ground.Rules
variable {m : Tests R} {c : Bin R.I} {x y : R.Point} {h : Good R e}

namespace Pair
variable (s : Pair m p c)

abbrev startBits := s.outer.basis (a:=s.a) rfl

def outTest (T : Above s.q → R.I → Prop) :=
  Receives (R:=R) s.startBits (fun t => atRows s.left t.val) (fun _ => T) (rowName m)

theorem getOut {E} {T : Above s.q → R.I → Prop}
    (a : s.startBits.Valid (fun t => atRows s.left t.val) (fun _ => T) E) :
    Possible (s.outTest T) := by
  apply openInjection a (rowName m) (fun i => everyWord s.pin (some i,[]))
  intro g i
  change move g.val (Tab.name (s.left.row i)) ≈ₜ Tab.name (s.left.row (g.val • i))
  rw [← s.left.row_fixed g.val g.2]
  exact Tab.shift g.val _

end Pair

end Frame
end Suborder
end Setup
end
end DiagramStage.Construction
