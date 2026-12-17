import FJ.SetTheory.PartitionPrinciple.Forcing.Repetitions

/-! Realizing all the copies by ground permutations and combining the
profile test with binary activation. -/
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
namespace Tile

variable {s r : Tile P T I kind} {i j : I}

theorem anchored (z : Room P T G kind) (a : p.Along s β) (b : p.Along t β)
    (e : s.level = t.level) : ∃ g : G, g • s = t ∧ (sites P T kind).Fix p g := by
  obtain ⟨g,k⟩ := relabel z e
  refine ⟨g,k,?_⟩
  rintro i ⟨x,l⟩
  have u : (g • s).puts (shift β x) (g • i) := (moved g _ _ _).mpr (a.carry l)
  rw [k] at u
  exact t.single u (b.carry l)

theorem moveEdge (g : G) (h : s.Edge i j) : (g • s).Edge (g • i) (g • j) :=
  let ⟨p,u,v⟩ := h
  ⟨p,(moved _ _ _ _).mpr u,(moved _ _ _ _).mpr v⟩

omit [Colored G kind] in
theorem misses {g : G} (h : (sites P T kind).Fix p g) (u : ¬p.contains i) :
    ¬p.contains (g • i) := by
  intro k
  have e := h.inv _ k
  rw [cancelAct] at e
  exact u (e.symm ▸ k)

end Tile

namespace Repetitions
variable {v : Vertex (Above q)} (B : Repetitions v p t α β E K)

def turn (z : Tile.Room P T G kind) (i : K) :=
  Classical.choose (Tile.anchored z B.witness (B.returns i) (B.level i).symm)

theorem aligns (z : Tile.Room P T G kind) (i : K) :
    B.turn z i • t = B.atCopy i ∧ (Tile.sites P T kind).Fix p (B.turn z i) :=
  Classical.choose_spec (Tile.anchored z B.witness (B.returns i) (B.level i).symm)

def group (room : Fillable P T kind) (two : Builds P T DiagramForcing.Two) (three : Builds P T (Option DiagramForcing.Two))
    (supply : Tile.Room P T G kind) :
    Ground.Copies (Tile.ground room two three supply) K p t where
  perm := B.turn supply
  root := B.witness.below
  fixed i := (B.aligns supply i).2
  apart i j e := by
    rw [(B.aligns supply i).1,(B.aligns supply j).1]
    exact B.separated i j e

theorem realized (z : Tile.Room P T G kind) (i : K) {j : I}
    (a : t.contains j) (b : ¬p.contains j)
    (c : ¬Flat v → ∃ h, t.Edge j h ∧ ¬p.contains h) : Matches v (B.turn z i • j) := by
  obtain ⟨e,f⟩ := B.aligns z i
  have u := (Tile.moves (B.turn z i) t j).mpr a
  rw [e] at u
  apply B.profile u (Tile.misses f b)
  intro n
  obtain ⟨h,g,k⟩ := c n
  have m := Tile.moveEdge (B.turn z i) g
  rw [e] at m
  exact ⟨_,m,Tile.misses f k⟩

end Repetitions
end
end DiagramForcing
#print axioms DiagramForcing.Repetitions.realized
