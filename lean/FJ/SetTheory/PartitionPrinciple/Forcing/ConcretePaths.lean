import FJ.SetTheory.PartitionPrinciple.Forcing.TileActions
import FJ.SetTheory.PartitionPrinciple.Diagrams.Suffixes.History

/-! Apply the horizontal list theorem to genuine two-sorted
placements over a fixed support. No bound on the multiplicity of
child positions over any parent position is used. -/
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
open HorizontalWords (Joins)
open DiagramAlignments (Placement Ideal Align)

open Ground.Above (sitesAt)
open HorizontalSuffix (History)

namespace Tile
variable {x : T ⊕ P} {f u : P} {i : I}

def atSlot (t : Tile P T I kind) (z : T ⊕ P) : I := by
  classical
  exact if h : openAt t.level z then t.index z h else t.index (.inl 1) trivial

theorem atSlot_eq (h : t.puts x i) : t.atSlot x = i := by
  unfold atSlot
  rw [dif_pos (allowed h)]
  exact idx_eq h _

def placement (t : Tile P T I kind) : Placement P T I where
  parent x := t.atSlot (.inl x)
  child p := t.atSlot (.inr p)

variable [Joins T]

theorem placedIn (a : p.Along t f) (h : p.contains i) : t.placement.inDiagram f i := by
  obtain ⟨x,k⟩ := h
  have v := a.carry k
  have u := Point.range (a.allowedAt k)
  cases x with
  | inl x => exact Or.inl ⟨_,u,atSlot_eq v⟩
  | inr y => exact Or.inr ⟨_,u,atSlot_eq v⟩

theorem matchSlots (g : G) (a : p.Along t f) (b : (g • p).Along t u) :
    t.placement.Match (g • ·) f u := by
  have lift : ∀ x : T ⊕ P, openAt p.level x →
      g • t.atSlot (shift f x) = t.atSlot (shift u x) := by
    intro x h
    rw [atSlot_eq (a.carry (p.placed h)),atSlot_eq (b.carry ((moved g p _ _).mpr (p.placed h)))]
  refine ⟨fun x => lift (.inl x) trivial,?_⟩
  intro z h
  have l := System.fitsIff.mp (show fits f z from h)
  have e : source u = p.level := b.fromLevel
  rw [a.fromLevel] at l
  exact ⟨System.fitsIff.mpr (e.symm ▸ l),lift (.inr z) l⟩

end Tile

namespace Listing
variable {v : Vertex (Above q)} (A : Listing v)

def ideal (v : Vertex (Above q)) : Ideal P where
  mem f := ∃ g, Uses v g ∧ f ≤ g
  nonempty := by
    obtain ⟨g,_⟩ := givesFirst v
    exact ⟨_,_,g.property,Order.rfl⟩
  lower := fun h ⟨g,k,t⟩ => ⟨g,k,trans h t⟩
  directed := by
    rintro i j ⟨f,u,l⟩ ⟨g,w,r⟩
    obtain ⟨k,a,b,c⟩ := u.directed w
    exact ⟨k,⟨_,a,Order.rfl⟩,trans l b,trans r c⟩

variable [Joins T]
def arrows : DiagramAlignments.Path (ideal (q:=q) v) where
  atStep := A.atStep
  inside i := ⟨_,A.ok i,Order.rfl⟩
  mono := A.up _ _
  cofinal := by
    rintro _ ⟨_,h,e⟩
    obtain ⟨i,k⟩ := A.covers h
    exact ⟨i,trans e k⟩


def aligned (g : (v.stab (Club G q)).Elem) :
    Align A.arrows v.root.val.placement (g.val • ·) where
  aligned := A.lines g.val
  start := A.start g.ok
  inside := fun {_ f} h => ⟨f,⟨_,h.1.covers,h.2⟩,Order.rfl⟩
  moves := fun {l _} h => Tile.matchSlots g.val.val (A.map l) h.2
  later := A.later g.ok

variable {U : Type 1} [Order U]

theorem short (G : Type 1) [Group G] [Action G I] [Colored G kind]
    (H : History U T) : A.path.Short (sitesAt q) (Club G q) := by
  obtain ⟨c,h⟩ := HorizontalSuffix.Stage.codes A.arrows v.root.val.placement H.ops H.rules
    (fun g : (v.stab (Club G q)).Elem => (g.val • ·)) A.aligned
  refine ⟨c,?_⟩
  intro g k t
  obtain ⟨n,e⟩ := h g k t
  exact ⟨n,fun i z => e i (Tile.placedIn (A.map n) z)⟩

end Listing

variable {U : Type 1} [Order U] [Joins T]

theorem codedRoutes (H : History U T) (M : Gauge T) (pv : Test.Pick (Vertex (Above q))) :
    Nonempty (Routes.Fixed (Club G q) (Above q) I) := by
  apply Routes.build (sitesAt q) Ground.Above.live Ground.Above.rigid pv
  intro v
  obtain ⟨A⟩ := listing M v
  exact ⟨A.path,A.short G H⟩

end
end DiagramForcing
#print axioms DiagramForcing.codedRoutes
