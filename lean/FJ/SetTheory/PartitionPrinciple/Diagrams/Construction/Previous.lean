import FJ.SetTheory.PartitionPrinciple.Diagrams.Construction.Category

/-!
Transport the previous system along the actual horizontal inclusion.
This produces the old position data used by the word construction.
The order and products of positions do not change.
-/
namespace DiagramStage
open LiftedProbe DiagramAlignments HorizontalProbe HorizontalWords LiftedIntervals
open Monoid
open Order (trans)
attribute [local instance] mode
noncomputable section

variable {P T : Type 1} [Monoid T] [Joins T] [Order P] [Mul P] [System P T] {A : Path T}
open DiagramStage.System (endpt root)
open Element (originalLE origInject)
section
variable {x y z : T}
omit [Joins T] in
theorem compare (A : Path T) : A.ofOld x ≤ A.ofOld y ↔ x ≤ y := originalLE

omit [Joins T] in
theorem same (A : Path T) (h : A.ofOld x = A.ofOld y) : x = y := origInject h

theorem inBase (A : Path T) (x : T) : Step.prior (A.ofOld x) := ⟨x,rfl⟩

theorem horizontalJoin (A : Path T) (h : Join x y z) :
    Join (A.ofOld x) (A.ofOld y) (A.ofOld z) := by
  refine ⟨(compare _).mpr h.left,(compare _).mpr h.right,?_⟩
  intro r k t
  obtain ⟨_,⟨u,rfl⟩,l,m,n⟩ := someOld (inBase A x) (inBase A y) k t
  exact trans ((compare A).mpr (h.least ((compare A).mp l) ((compare A).mp m))) n
end

structure Prev (P : Type 1) {T : Type 1} [Monoid T] (A : Path T) where
  val : P

namespace Prev
variable {p q r : Prev P A}

omit [Joins T] [Order P] [Mul P] [System P T] in
theorem ext (h : p.val = q.val) : p = q := by
  cases p; cases q; cases h; rfl

instance data : Data (Prev P A) A.Carrier where
  le p q := p.val ≤ q.val
  rfl := Order.rfl
  trans := Order.trans
  antisymm := fun h k => ext (Order.antisymm h k)
  mul p q := ⟨p.val*q.val⟩
  hor p := A.ofOld (endpt p.val)
  act p := A.ofOld (root p.val)
  size _ := 0
  letter _ := False

theorem fits : Fits p q ↔ System.fits p.val q.val := compare A

theorem oldJoin (h : Compatible p q) :
    ∃ j, Join p q j ∧ Join (Data.hor p) (Data.hor q) (Data.hor j) := by
  obtain ⟨r,l,t⟩ := h
  obtain ⟨u,m,n⟩ := System.joins (p := p.val) (q := q.val) ⟨r.val,l,t⟩
  exact ⟨⟨u⟩,⟨m.left,m.right,fun h k => m.least h k⟩,horizontalJoin A n⟩

instance previous : Original (Prev P A) A.Carrier where
  horiz h := (compare A).mpr (System.hor h)
  active h := (compare A).mpr (System.active h)
  vertical := fun {p q r} h k u t =>
    System.vertical (p := p.val) (q := q.val) (r := r.val) h k (same A u) ((compare A).mp t)
  factor := by
    intro p r h
    obtain ⟨q,k,l⟩ := System.divide (p := p.val) (r := r.val) h
    exact ⟨⟨q⟩,fits.mpr k,ext l⟩
  actProduct h := congrArg A.ofOld (System.mulRoot (fits.mp h))
  horProduct h := congrArg A.ofOld (System.mulEnd (fits.mp h))
  sameLeft h k t u := ext (System.sameLeft h (same A k) (fits.mp t) (fits.mp u))
  intersection := oldJoin
  original _ := inBase A _
  extend := by
    rintro p d ⟨y,rfl⟩ h
    obtain ⟨q,u,k,l⟩ := System.restrictTo (p := p.val) ((compare (y := y) A).mp h)
    exact ⟨⟨q⟩,u,congrArg A.ofOld k,congrArg A.ofOld l⟩
  idP := ⟨System.identity⟩
  horId := congrArg A.ofOld (System.top (P := P))
  actId := congrArg A.ofOld (System.base (P := P))
  unit p := ext (System.unit p.val)
  start p := System.initial p.val
  range p := (compare A).mpr (System.bound p.val)
  oldStep _ := inBase A _
  extendsLeft := fun {p q} h => System.extend (p := p.val) (q := q.val) (fits.mp h)
  cancelOrder := fun {p q r} h k =>
    System.order (p := p.val) (q := q.val) (r := r.val) (fits.mp h) (fits.mp k)
  compose h k t := by
    obtain ⟨u,v⟩ := System.assoc (fits.mp h) (fits.mp k) (fits.mp t)
    exact ⟨fits.mpr u,ext v⟩

end Prev
end
end DiagramStage
#print axioms DiagramStage.Prev.previous
