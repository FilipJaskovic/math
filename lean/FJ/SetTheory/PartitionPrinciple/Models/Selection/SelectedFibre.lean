import FJ.SetTheory.PartitionPrinciple.Models.Selection.SelectedEdges

/-! The column for a fixed parent in the restricted order. -/

namespace DiagramStage.Construction
open LiftedProbe (Order)
open HorizontalProbe (Monoid)
open DiagramStage.System (source endpt root)
open DiagramForcing DiagramSelection LocalClasses
open Ground (Above)
noncomputable section

variable {M N κ : Type 1} [Index M]

open CountableGround.Closure
namespace Setup
variable {S : Setup M N}
namespace Suborder

namespace Frame
variable {R : Frame S}

variable {q : R.D} {r s : Above q} {v w : Vertex (Above q)}

open Ground
variable [Capacity M] {p : R.D}

open Ground.Arrays
variable {i j : R.I} {a : Marked R.ground κ}


def fibre (κ : Type 1) (j : R.I) : Table R.ground κ :=
  fun i => Value.close (fun a => Edge a.dia i j)

theorem holds (h : Edge a.dia i j) : (fibre κ j i).holds a :=
  Value.close_intro fun _ t => R.roster.later t.dia h

theorem read (h : (fibre κ j i).holds a) (k : R.ground.has a.dia i) : Edge a.dia i j := by
  obtain ⟨t,e,l⟩ := h a Order.rfl
  exact Tile.Edge.earlier l e.dia k

theorem sendFibre (g : R.G) (h : (fibre κ j i).holds a) :
    (fibre κ (g • j) (g • i)).holds (g • a) := by
  apply (DenseHere.move g).mpr
  intro b l
  obtain ⟨c,k,m⟩ := h b l
  exact ⟨_,k,moveEdge g m⟩

theorem fixedFibre (m : R.ground.has p j) : Supports p (fibre κ j) := by
  intro g f
  have w : g • j = j := f _ m
  funext i
  apply Value.ext
  intro a
  constructor
  · intro b
    have h := sendFibre (κ:=κ) (j:=j) (a:=Inv.inv g • a) (i:=Inv.inv g • i) g b
    simpa only [undoAct,w] using h
  intro b
  have u := sendFibre (Inv.inv g) b
  rw [show Inv.inv g • j = j from actInjective g ((undoAct g j).trans w.symm)] at u
  exact u

theorem avoids (m : R.ground.has p j) (c : Bits R.I κ) :
    Avoids p (fibre κ j) (far p) c := by
  rintro t _ _ ⟨i,⟨_,_,k,h,u⟩,w⟩
  exact u ((Tile.Edge.single (read w h.source) h) ▸ m)

theorem available [FitsRows M κ] (m : R.ground.has a.dia j) (z : j.1 = true) :
    a.bits.Dense (Witnessed (fibre κ j) (near a.dia)) := by
  intro c h
  obtain ⟨b,v,f,y,_⟩ := R.wide.cover a h none
  obtain ⟨t,k,w⟩ := next f
  obtain ⟨i,l,r⟩ := Tile.freshAt (p:=b.dia.val) (t:=t.val) k w S.D.A.proper
    (j:=R.forget j) z (R.ground.mono v.dia m)
  let e : b.dia ≤ t := Tile.Along.below k
  refine ⟨c,Bits.Extends.self _,enlarge b t e,
    R.lift i (inside t l.source),⟨w,Order.trans v.dia e,fun q => r
      (Tile.subset (s:=a.dia.val) (t:=b.dia.val) v.dia _ q),_,l,m⟩,holds l,?_⟩
  rw [← y]
  exact fun _ _ _ h => h

def region (q : R.D) (j : R.I) (r : Above q) (i : R.I) := Edge r.val i j

theorem exact (q : R.D) (j : R.I) :
    recorded R.ground (fibre κ j) (region q j) ∧ determined R.ground (fibre κ j) := by
  constructor
  · intro r i
    constructor
    · intro u
      exact ⟨Tile.Edge.source u,fun m e => holds (e.symm ▸ u : Edge m.dia i j)⟩
    rintro ⟨b,l⟩
    exact read (l (Marked.bare R.ground κ r.val) rfl) b
  intro m n i e x y
  exact holds (e ▸ read y x : Edge n.dia i j)

end Frame
end Suborder
end Setup
end
end DiagramStage.Construction
