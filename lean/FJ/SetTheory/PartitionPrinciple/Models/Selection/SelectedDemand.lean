import FJ.SetTheory.PartitionPrinciple.Models.Selection.SelectedFailure

/-! An active proposed relation from a wellordered list to the
child set gives one Boolean request per digit. All requests have
the same support. Local density tests are made on marked conditions. -/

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
variable {spec : Stage μ → Prop} {S : Setup μ N spec}
namespace Suborder

namespace Frame
variable [Presentation S] {R : Frame S}


open CountableGround Event SymmetricTree Tree Name Event.Stage
open ProductName SymmetricTree.Stock
variable {e : State R.Pos R.I} {p q : R.Pos} {i j : R.I}


variable {A : Type 1} {x : R.Point} {m : R.P}

theorem encounter {L : R.P → Prop} (d : DenseHere m L) :
    Possible (fun e => (R.run.filter e).seen m →
      ∃ t, has e t ∧ (R.run.filter e).seen t ∧ L t) := by
  have z : dense (Ground.settle L) := fun t => Ground.settleDense L t t Order.rfl
  apply (R.run.meet _ z).map
  rintro e ⟨t,a,b,u|v⟩ l
  · exact ⟨t,a,b,u⟩
  obtain ⟨s,_,k,g⟩ := (R.run.filter e).common _ _ l b
  obtain ⟨r,w,h⟩ := d s k
  exact (v _ (Order.trans g w) h).elim

namespace Pool
open Ground

def request (x : R.Point) (a : A) : Table R.board ArraySize.K :=
  fun i => R.run.basis.mem (Tree.pair none (digit a) (point i)) x

theorem moved (a : A) (g : R.G) (v : move g x ≈ₜ x) (i : R.I) (m : R.P) :
    (request x a (g • i)).holds (g • m) ↔ (request x a i).holds m := by
  have u : move g (Tree.pair none (digit a) (point i)) ≈ₜ
      Tree.pair none (digit a) (point (g • i)) := by
    rw [move_pair]
    exact pair_match (move_constant _ _) (moveBadge _ _)
  exact (atoms R.board ArraySize.K).mem_move atoms_move u v

theorem keeps (a : A) (l : fixes p x) : Supports p (request x a) := by
  intro g f
  funext i
  apply Value.ext
  intro m
  have t := moved a g (l _ f) (Inv.inv g • i) (Inv.inv g • m)
  rw [undoAct,undoAct] at t
  exact t.symm

theorem reads (h : Good R e) (b : ListTest R.C A e) (y : Used R.names e x)
    {a : A} (u : has e a) (v : has e i) :
    Basis.reads (R.run.filter e) (request x a i) ↔
      Material.edge (h.read.see x) (h.read.num a) (h.labAt i) := by
  have l := h.read.tag b.toDigits u
  have w := h.pointUsed v
  refine (h.read.belongs (l.pair w h.read.shape) y).trans ?_
  rw [h.read.two l w]
  exact Iff.rfl

end Pool
end Frame
end Suborder
end Setup
end
end DiagramStage.Construction
open DiagramStage.Construction.Setup.Suborder.Frame
#print axioms Pool.keeps
#print axioms encounter
