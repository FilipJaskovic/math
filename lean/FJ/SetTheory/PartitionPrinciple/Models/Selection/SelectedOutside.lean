import FJ.SetTheory.PartitionPrinciple.Models.Selection.SelectedBounded

/-! A name for the children outside the horizontal part of a
placement and its interpretation on the retained diagrams. -/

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


variable {m : Tests R} {c : Bin R.I} {x y : R.Point}

namespace Pair
variable (s : Pair m p c)


def outsideAt (u : Above s.q × R.I) := s.inventory.out u.1 u.2

def outsideName : R.Point :=
  portion s.outsideAt (fun u => some (bareGuard u.1.val)) (fun u => point u.2)

theorem along (g : H s.q) (r : Above s.q) (i : R.I) :
    s.inventory.out (g • r) (g • i) ↔ s.inventory.out r i := by
  let Z := s.outer
  change Ground.Arrays.inOuter Z (g • r) (g • i) ↔ Ground.Arrays.inOuter Z r i
  unfold Ground.Arrays.inOuter
  rw [Z.window.moved,Z.pos.fix.acts,Z.pos.fix.acts,Z.pos.fix.index,R.ground.moved,R.ground.moved]

theorem outsideOld : R.names.old s.outsideName := by
  constructor
  · refine ⟨[s.q],?_⟩
    intro g l
    let a : H s.q := ⟨g,l _ (List.mem_singleton.mpr rfl)⟩
    apply matching.mpr
    constructor
    · rintro ⟨⟨r,i⟩,v⟩
      exact ⟨⟨(a • r,a • i),(s.along a r i).mpr v⟩,
        congrArg some (bareMove _ _),moveBadge _ _⟩
    rintro ⟨⟨r,i⟩,v⟩
    let b := Inv.inv a
    have u := moveBadge (D:=R.D) a.val (b • i)
    have k := bareMove a.val (b • r).val
    change move g (point (b • i)) ≈ₜ point (a • (Inv.inv a • i)) at u
    change g • bareGuard (b • r).val = bareGuard (R:=R) (a • (Inv.inv a • r)).val at k
    rw [undoAct] at u k
    exact ⟨⟨(b • r,b • i),(s.along b r i).mpr v⟩,congrArg some k,u⟩
  exact fun _ => pointOld _

structure Outside (e : State R.D R.I) : Prop where
  active : Used R.names e s.outsideName
  cut : restricts e s.outsideAt
  both : combo e (Above s.q) R.I
  above : ∀ r : Above s.q, has e r ↔ has e r.val

theorem prepareOutside : Possible s.Outside := by
  apply ((Possible.haveAt₁ s.outsideName).and ((restrictTest s.outsideAt).and
    ((Event.Stage.combine (Above s.q) R.I).and (aboveTest (R:=R) s.q)))).map
  exact fun _ ⟨a,b,d,k⟩ => ⟨⟨s.outsideOld,a⟩,b,d,k⟩

variable {s}
theorem Outside.labels (v : s.Outside e) (h : Good R e) :
    Decodes h (Tokens.simple s.inventory.out) point (Material.el (h.read.see s.outsideName)) := by
  apply h.simple
  intro z
  refine (h.read.part v.cut v.active z).trans ?_
  constructor
  · rintro ⟨⟨r,i⟩,w,l,u,k⟩
    obtain ⟨t,j⟩ := (v.both r i).mp w
    exact ⟨r,i,⟨(v.above r).mp t,u.2⟩,j,l,k⟩
  rintro ⟨r,i,⟨t,g⟩,j,l,k⟩
  exact ⟨(r,i),(v.both _ _).mpr ⟨(v.above _).mpr t,j⟩,l,
    (bareSeen _).mpr g,k⟩

end Pair
end Frame
end Suborder
end Setup
end
end DiagramStage.Construction
open DiagramStage.Construction.Setup.Suborder.Frame
#print axioms Pair.Outside.labels
