import FJ.SetTheory.PartitionPrinciple.Forcing.Ground.ChooseOrders
import FJ.SetTheory.PartitionPrinciple.Models.SymmetricNames.NameParent

/-! A prescribed parent, at an arbitrary starting condition.
Prepare both the comparison of this one fibre and the square
of the parent set. The same array will supply the three maps. -/

namespace DiagramStage.Construction
open LiftedProbe (Order)
open HorizontalProbe (Monoid)
open DiagramStage.System (source endpt root)
open DiagramForcing DiagramSelection LocalClasses
open Ground (Above)
noncomputable section

variable {M N κ : Type 1} [Index M] [Capacity M]

open Ground
namespace Setup
variable {S : Setup M N} {j : labels N} {c : Bits (labels N) κ} {p : S.conditions}

structure AtParent (S : Setup M N) (j : labels N)
    (c : Bits (labels N) κ) (p : S.conditions) where
  a : Marked S.ground κ
  prev : p ≤ a.dia
  bits : a.bits = c
  original : a.dia.Full
  held : a.dia.contains j
  side : j.1 = true
  q : S.conditions
  placed : a.dia.Along q S.D.A.E
  full : q.Full
  length : Size M κ
  pick : Test.Pick (Vertex (Above q))

theorem prepareParent (S : Setup M N) (side : j.1 = true)
    (size : Size M κ) (c : Bits (labels N) κ) (p : S.conditions) :
    Nonempty (AtParent S j c p) := by
  letI := size.fitsRows
  obtain ⟨a,d,b,f,u⟩ := S.addBits p c (Size.nat.output (fun _ => j))
  obtain ⟨q,v,w⟩ := Tile.next S.fill a.dia f S.unit S.D.spare
  exact ⟨a,d,b,f,u _ ⟨0,rfl⟩,side,q,v,w,size,fun _ h =>
    ⟨Classical.choose h,Classical.choose_spec h⟩⟩

namespace AtParent
variable (b : AtParent S j c p)

def data : S.payload b.a.dia b.q κ :=
  freeze b.original b.full b.placed b.length b.pick

theorem later : p ≤ b.q := Order.trans b.prev b.placed.below

def rows : Rows S.ground κ b.q where
  stock := (ListOfTables.all S.ground κ).stock
  domain := fibre S.ground κ j
  row _ := fibre S.ground κ j
  fixed := (fibre_fixed (J:=S.ground) b.held).up b.placed.below
  row_fixed _ h _ := (fibre_fixed (J:=S.ground) b.held).up b.placed.below _ h
  admitted _ := ⟨_,rfl⟩

theorem witnessed :
    Supports b.a.dia b.rows.domain ∧
      Avoids b.a.dia b.rows.domain b.data.far b.a.bits ∧
      b.a.bits.Dense (Witnessed b.rows.domain b.data.near) :=
  S.atParent rfl b.held b.side b.data rfl rfl

def sphere (r : Above b.q) (i : labels N) := r.val.Edge i j

theorem exact :
    Arrays.recorded S.ground b.rows.domain b.sphere ∧
    Arrays.determined S.ground b.rows.domain := by
  constructor
  · intro r i
    constructor
    · intro h
      refine ⟨Tile.Edge.source h,?_⟩
      intro m e
      apply fibre_holds
      rw [e]
      exact h
    rintro ⟨x,k⟩
    exact fibre_read (k (Marked.bare _ _ r.val) rfl) x
  intro m n i e h u
  apply fibre_holds
  rw [← e]
  exact fibre_read u h


abbrev marks := b.data.basis (a:=b.a) rfl

abbrev fromOne := Clauses b.marks.Below (Above b.q) (labels N) (labels N)
abbrev fromPair := Clauses b.marks.Below (Above b.q) (Visible.Pair (labels N)) (labels N)

open Arrays
variable (s t : b.fromOne) (w : b.fromPair)

def table {V : Type 1} [Action (S.group b.q) V]
    (T : Clauses b.marks.Below (Above b.q) V (labels N)) :=
  Fixing.translateLabels (S.group b.q) T

def verified (F : labels N → κ → Bool) : Prop :=
  Checked (Tokens.simple (inParents b.data)) (Tokens.simple b.sphere)
    ((b.table s).slice (fun c => c.val.Read F)) ∧
  Checked (Tokens.simple b.sphere) (Tokens.simple (inParents b.data))
    ((b.table t).slice (fun c => c.val.Read F)) ∧
  Checked (Tokens.simple (packets PUnit.{2} DiagramForcing.Two (inParents b.data))) (Tokens.simple (inParents b.data))
    ((b.table w).slice (fun c => c.val.Read F))

end AtParent
end Setup
end
end DiagramStage.Construction

open DiagramStage.Construction.Setup
#print axioms prepareParent
#print axioms AtParent.exact
