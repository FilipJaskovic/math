import FJ.SetTheory.PartitionPrinciple.Models.Selection.SelectedDialogue

/-! Transfer the comparison language from the binary array to
the retained names. Only retained rows and labels are used. -/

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

variable {m : Tests R} {z : Tab R} {x y : R.Point} {w : WordIndex R}

variable {L : Speech q} {r t : Above q} {a : R.P} {c : Bin R.I}


theorem Good.holds (h : Good R e) (f : Located R e) (u : has e i)
    (v : (Event.down e.d).seen q) :
    ∃ r : Above q, here e r ∧ R.board.has r.val i := by
  obtain ⟨p,g,k⟩ := f.witness i u
  obtain ⟨r,d,l⟩ := h.above v g
  exact ⟨r,d,R.board.mono l k⟩

namespace Meaning
variable {v : WordIndex R} (b : Meaning m L e) (h : Good R e)
include b h

theorem reads (w : WordIndex R) (i : R.I) :
    Basis.reads (R.run.filter e) (decode m w i) ↔ ∃ r, here e r ∧ L.read r w i := by
  constructor
  · rintro ⟨a,d,u⟩
    obtain ⟨r,k,t⟩ := h.above b.present d.2
    exact ⟨r,k,b.up t d.1 u⟩
  rintro ⟨r,k,v⟩
  obtain ⟨a,g,l,u⟩ := b.down v
  exact ⟨a,⟨l,show (Event.down e.d).seen a.dia by rw [g]; exact k.2⟩,u⟩

theorem set (f : Located R e) (u : has e i) :
    Basis.reads (R.run.filter e) (m.X i) ↔ ∃ r, here e r ∧ L.domain r i := by
  refine (b.reads h (none,[]) i).trans ?_
  constructor
  · rintro ⟨r,k,l⟩
    obtain ⟨s,d,x⟩ := h.holds f u b.present
    obtain ⟨t,c,o,a⟩ := h.common k d
    exact ⟨t,c,b.use (R.board.mono a x) (L.later o l)⟩
  rintro ⟨r,k,l⟩
  exact ⟨r,k,b.domain l⟩

theorem equivalent (c : here e t) (u : L.same t w v) (i : R.I) :
    Basis.reads (R.run.filter e) (decode m w i) ↔
    Basis.reads (R.run.filter e) (decode m v i) := by
  rw [b.reads h,b.reads h]
  constructor
  · rintro ⟨r,d,a⟩
    obtain ⟨s,k,o,l⟩ := h.common c d
    exact ⟨s,k,(L.equal u _ o i).mp (L.later l a)⟩
  rintro ⟨r,d,a⟩
  obtain ⟨s,k,o,l⟩ := h.common c d
  exact ⟨s,k,(L.equal u _ o i).mpr (L.later l a)⟩

theorem different (d : here e t) (u : Speech.apart L w v t i) :
    Basis.reads (R.run.filter e) (decode m w i) ∧
      ¬Basis.reads (R.run.filter e) (decode m v i) := by
  refine ⟨(b.reads h _ _).mpr ⟨t,d,u.1⟩,fun a => ?_⟩
  obtain ⟨r,k,g⟩ := (b.reads h _ _).mp a
  obtain ⟨s,_,o,l⟩ := h.common d k
  exact u.2 s o (L.later l g)

end Meaning
end Frame
end Suborder
end Setup
end
end DiagramStage.Construction
open DiagramStage.Construction.Setup.Suborder.Frame
#print axioms Meaning.set
#print axioms Meaning.different
