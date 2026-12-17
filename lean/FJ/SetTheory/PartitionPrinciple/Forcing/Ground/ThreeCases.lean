import FJ.SetTheory.PartitionPrinciple.Forcing.Ground.CohenDecisions
import FJ.SetTheory.PartitionPrinciple.Forcing.TileWindows

/-!
The case distinction is a dense choice of a binary condition
on the original support. The positive alternatives ask for just
one specified ground test of that binary condition.
-/
namespace DiagramForcing
open LiftedProbe (Order Join leOfEq)
open LiftedProbe.Order (trans)
open HorizontalProbe (Monoid)
open DiagramStage (System)
open DiagramStage.System (endpt root source fits)
open DiagramSelection
noncomputable section

variable {T P G I : Type 1} [Monoid T] [Order P] [Mul P] [System P T]
open LocalClasses
open Ground (Above)
open Point
variable {kind : I → Bool} {q p t : Tile P T I kind} {K L κ : Type 1} {α β E : P}
variable [Group G] [Action G I] [Colored G kind]
  {room : Fillable P T kind} {two : Builds P T DiagramForcing.Two}
  {three : Builds P T (Option DiagramForcing.Two)} {supply : Tile.Room P T G kind}
open Ground
namespace Final
variable {a b : Marked (Tile.ground room two three supply) κ} {X : Table (Tile.ground room two three supply) κ}

private theorem moveEdge (g : G) {i j : I} (h : t.Edge i j) :
    (g • t).Edge (g • i) (g • j) := by
  obtain ⟨x,u,v⟩ := h
  exact ⟨_,(Tile.moved g t _ _).mpr u,(Tile.moved g t _ _).mpr v⟩

theorem near_move (g : G) (h : (Tile.ground room two three supply).Fix p g) (t : Tile P T I kind) (i : I)
    (x : Near p t i) : Near p (g • t) (g • i) := by
  obtain ⟨l,d,w,j,u,v⟩ := x
  have e : g • p = p := Tile.rigid _ _ h
  refine ⟨l,?_,?_,g • j,moveEdge g u,?_⟩
  · exact e ▸ OrderedAction.mono g d
  · intro k
    exact w ((Tile.moves g _ _).mp (e.symm ▸ k))
  rw [h j v]
  exact v

theorem far_move (g : G) (h : (Tile.ground room two three supply).Fix p g) (t : Tile P T I kind) (i : I)
    (x : Far p t i) : Far p (g • t) (g • i) := by
  obtain ⟨l,d,j,u,w⟩ := x
  have e : g • p = p := Tile.rigid _ _ h
  refine ⟨l,?_,g • j,moveEdge g u,?_⟩
  · exact e ▸ OrderedAction.mono g d
  intro k
  exact w ((Tile.moves g _ _).mp (e.symm ▸ k))

def Decision (p : Tile P T I kind) (X : Table (Tile.ground room two three supply) κ) (c : Bits I κ) :=
  (Avoids p X (Far p) c ∧ Avoids p X (Near p) c) ∨
  (Avoids p X (Far p) c ∧ c.Dense (Witnessed X (Near p))) ∨
  c.Dense (Witnessed X (Far p))

theorem decide (wide : (Tile.ground room two three supply).Wide κ Tile.Full)
    (base : a.dia = p) (sup : Supports (J:=(Tile.ground room two three supply)) p X) :
    ∃ b : Marked (Tile.ground room two three supply) κ, a ≤ b ∧ b.dia = p ∧
      Decision (supply:=supply) (room:=room) (two:=two) (three:=three) p X b.bits := by
  obtain ⟨v,k,r,u|d⟩ := decideAt (J:=Tile.ground room two three supply) wide base sup (far_move (room:=room) (two:=two)
    (three:=three) (supply:=supply))
  · obtain ⟨b,h,e,w⟩ := decideAt (J:=Tile.ground room two three supply) wide r sup (near_move (room:=room) (two:=two)
      (three:=three) (supply:=supply))
    have l := Avoids.up (J:=Tile.ground room two three supply) u (e:=b.bits) (fun _ _ _ z => h.data z)
    exact ⟨b,trans k h,e,w.elim (fun q => .inl ⟨l,q⟩) (fun q => .inr (.inl ⟨l,q⟩))⟩
  exact ⟨v,k,r,.inr (.inr d)⟩

end Final
end
end DiagramForcing
#print axioms DiagramForcing.Final.decide
