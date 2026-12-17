import FJ.SetTheory.PartitionPrinciple.Models.Selection.SelectedModel

/-! An invariant list of triples gives a graph name over the
selected stock. A triple consists of a guard and two point names.
Only transport in the forward direction needs to be specified. -/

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


def bareGuard (p : R.Pos) : R.C := ⟨emptyBits R.I ArraySize.K,p⟩
omit [Columns μ] in
theorem bareMove (g : R.G) (p : R.Pos) :
    g • bareGuard p = bareGuard (g • p) := by
  change Node.mk (g • emptyBits R.I ArraySize.K) (g • p) = _
  have k : g • emptyBits R.I ArraySize.K = emptyBits R.I ArraySize.K := by
    apply Bits.ext
    exact fun _ _ _ => Iff.rfl
  rw [k]
  rfl

theorem bareSeen (p : R.Pos) :
    enabled (R.run.on e) (some (bareGuard p)) ↔ (Event.down e.d).seen p :=
  ⟨fun t => t.2,fun k => ⟨fun _ _ _ t => t.elim,k⟩⟩

variable {A : Type 1}
structure Picture (R : Frame S) (A : Type 1) where
  used : A → Prop
  mark : A → R.C
  x : A → R.Point
  y : A → R.Point

namespace Picture
variable (b : Picture R A)

def name := Event.Stage.graph b.used (fun i => some (b.mark i)) b.x b.y
def ready := Available (D:=R.Pos) (I:=R.I) b.used (fun i => some (b.mark i)) b.x b.y
omit [Columns μ] in
theorem prepare : Possible b.ready := Event.Stage.available _ _ _ _

structure Supported (p : R.Pos) : Prop where
  first : ∀ i, b.used i → R.names.old (b.x i)
  second : ∀ i, b.used i → R.names.old (b.y i)
  shift : ∀ g : R.G, R.board.Fix p g → ∀ i, b.used i →
    ∃ j, b.used j ∧ g • b.mark i = b.mark j ∧
      move g (b.x i) ≈ₜ b.x j ∧ move g (b.y i) ≈ₜ b.y j

variable {b}
omit [Columns μ] in
theorem Supported.old (h : b.Supported p) : R.names.old b.name := by
  constructor
  · refine ⟨[p],?_⟩
    intro g l
    have k := l p (List.mem_singleton.mpr rfl)
    have f {a t : A} (u : move g (b.x a) ≈ₜ b.x t) (v : move g (b.y a) ≈ₜ b.y t) :
        move g (Tree.pair none (b.x a) (b.y a)) ≈ₜ Tree.pair none (b.x t) (b.y t) := by
      rw [move_pair]
      exact pair_match u v
    apply matching.mpr
    constructor
    · rintro ⟨i,u⟩
      obtain ⟨j,w,z,a,t⟩ := h.shift g k i u
      exact ⟨⟨j,w⟩,congrArg some z,f a t⟩
    rintro ⟨j,w⟩
    obtain ⟨i,u,z,a,t⟩ := h.shift (Inv.inv g) k.inv j w
    have r {x y : R.Point} (v : move (Inv.inv g) x ≈ₜ y) : move g y ≈ₜ x := by
      have m := move_same (g:=g) v.symm
      rwa [move_undo] at m
    exact ⟨⟨i,u⟩,congrArg some ((congrArg (g • ·) z.symm).trans (undoAct _ _)),f (r a) (r t)⟩
  exact fun v => HS_pair _ (h.first _ v.property) (h.second _ v.property)

theorem edges (g : Good R e) (u : b.ready e) (h : b.Supported p) (a t : R.V e) :
    Material.edge (g.read.see b.name) a t ↔ ∃ i, has e i ∧ b.used i ∧
      ProductName.on e.F (Event.down e.d) (b.mark i) ∧
      a = g.read.see (b.x i) ∧ t = g.read.see (b.y i) :=
  g.read.edges u h.old _ _

end Picture

end Frame
end Suborder
end Setup
end
end DiagramStage.Construction
open DiagramStage.Construction.Setup.Suborder.Frame
#print axioms Picture.edges
