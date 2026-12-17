import FJ.SetTheory.PartitionPrinciple.Models.Selection.SelectedSeed
import FJ.SetTheory.PartitionPrinciple.Models.SymmetricNames.AtomicMembership

/-! An arbitrary represented partition of a subset of the child
set supplies supported input tables on the selected order. -/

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

abbrev Tests (R : Frame S) := Ground.Membership R.board ArraySize.K
variable {x y : R.Point}


def input (x y : R.Point) : Tests R where
  X i := Atomic.restrict (i.1 = false) (R.run.basis.mem (point i) x)
  E i j := Atomic.restrict (i.1 = false ∧ j.1 = false)
    (R.run.basis.mem (Tree.pair none (point i) (point j)) y)

theorem inputPinned (u : R.names.old x) (v : R.names.old y) : pinned (input x y) := by
  obtain ⟨p,a,b⟩ := commonSupport u v
  refine ⟨p,fun g k => ⟨?_,?_⟩⟩
  · intro i m
    exact and_congr (by rw [sortI g i])
      ((atoms R.board ArraySize.K).mem_move atoms_move (moveBadge g i) (a _ k))
  intro i j m
  have z : move g (Tree.pair none (point i) (point j)) ≈ₜ
      Tree.pair none (point (g • i)) (point (g • j)) := by
    rw [move_pair]
    exact pair_match (moveBadge _ _) (moveBadge _ _)
  exact and_congr (by rw [sortI g i,sortI g j])
    ((atoms R.board ArraySize.K).mem_move atoms_move z (b _ k))

theorem inputChild (x y : R.Point) : only (input x y) := fun _ _ l => l.1

structure Located (R : Frame S) (e : State R.Pos R.I) : Prop extends Sides R e where
  witness : ∀ i, has e i → ∃ p, (Event.down e.d).seen p ∧ R.board.has p i

theorem located (R : Frame S) : Possible (Located R) := by
  have z (i : R.I) : Event.dense (fun p => R.board.has p i) := by
    intro p
    obtain ⟨q,a,_,_,v⟩ := R.coverBits p (emptyBits R.I ArraySize.K) (some i)
    exact ⟨q,a,v _ rfl⟩
  apply (R.sides.and (Possible.each fun i => Possible.diagram (z i))).map
  rintro _ ⟨s,w⟩
  exact ⟨s,fun i u => let ⟨p,a,b⟩ := w i u; ⟨p,Event.old a,b⟩⟩

theorem Family.located {U : Setup μ N} {A : Frame U} {a : State A.D A.I}
    (f : Family A a) : Located A a := by
  refine ⟨⟨f.side,f.sub⟩,?_⟩
  intro i u
  obtain ⟨_,_,⟨p,_,g,k⟩|⟨p,_,g,k⟩⟩ := f.total i u
  · exact ⟨p,g,Tile.Edge.source k⟩
  exact ⟨p,g,Tile.Edge.target k⟩

variable {h : Good R e} [Material.Sets (R.V e)]
structure Input (h : Good R e) (x y : R.Point) : Prop where
  family : Located R e
  left : Used R.names e x
  right : Used R.names e y
  sub : Material.sub (h.read.see x) (h.sort false)
  part : Material.Partition (h.read.see x) (h.read.see y)

namespace Input
variable (d : Input h x y)
include d

theorem child (u : has e i) (z : h.labAt i ∈ h.read.see x) : i.1 = false := by
  obtain ⟨j,b,k,t⟩ := (h.inSide d.family.toSides _ _).mp (d.sub _ z)
  exact (h.distinct u b t).symm ▸ k

theorem domain (u : has e i) :
    Basis.reads (R.run.filter e) ((input x y).X i) ↔ h.labAt i ∈ h.read.see x := by
  constructor
  · rintro ⟨m,v,_,b⟩
    exact (h.read.belongs (h.pointUsed u) d.left).mp ⟨m,v,b⟩
  intro z
  obtain ⟨m,v,b⟩ := (h.read.belongs (h.pointUsed u) d.left).mpr z
  exact ⟨m,v,d.child u z,b⟩

theorem relation (u : has e i) (v : has e j) :
    Basis.reads (R.run.filter e) ((input x y).E i j) ↔
      Material.edge (h.read.see y) (h.labAt i) (h.labAt j) := by
  have l := h.pointUsed u
  have r := h.pointUsed v
  have k := h.read.belongs (l.pair r h.read.shape) d.right
  rw [h.read.two l r] at k
  constructor
  · rintro ⟨m,t,_,b⟩
    exact k.mp ⟨m,t,b⟩
  intro z
  obtain ⟨m,t,b⟩ := k.mpr z
  have a := d.part.atDomain z
  exact ⟨m,t,⟨d.child u a.1,d.child v a.2⟩,b⟩

end Input
end Frame
end Suborder
end Setup
end
end DiagramStage.Construction
open DiagramStage.Construction.Setup.Suborder.Frame
#print axioms Input.relation
#print axioms inputPinned
