import FJ.SetTheory.PartitionPrinciple.Models.Selection.SelectedGraphsReady

/-! The three alternatives now refer to sets and graphs of the
same internal structure. -/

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


variable {c : Bin R.I} {x y : R.Point} {h : Good R e}
namespace Pair
variable (s : Pair (input x y) p c)

theorem five [Material.Sets (R.V e)] (fam : Family R e) (d : Input h x y) (l : s.Inspected e)
    (u : (R.run.filter e).seen s.endMark) {L : Speech (R:=R) s.q} {B : Ledger L R.P}
    (v : s.inventory.Passed e.F L B) (b : Meaning (input x y) L e) :
    Material.Five (h.read.see x) (h.read.see y) (h.sort true) (h.sort false) := by
  have D := d.elements b
  have Q := d.quotient b l.words
  have P := h.parents fam b.present
  rcases v.record.main with o|⟨a,j⟩|⟨a,j⟩
  · left
    have g : (Event.down e.d).seen s.a.dia := by
      obtain ⟨r,k,r'⟩ := b.present
      exact ⟨r,k,Order.trans s.le₁ r'⟩
    refine ⟨h.read.see x,_,fun _ => id,Bounded.wellordered h l.small g ?_⟩
    intro z m
    obtain ⟨r,i,_,k,w,t⟩ := (D.names _).mp m
    exact ⟨i,k,o _ _ w,t⟩
  · exact .inr (.inl ⟨_,_,injects Q P l.lowOut s.lowOut a,injects P D l.lowIn s.lowIn j⟩)
  have O := l.outside.labels h
  obtain ⟨m,k⟩ := l.outside.room h fam l.index u.2 l.other v.record.other
  exact .inr (.inr ⟨_,_,_,_,m,_,l.outside.sub h fam,l.tags.distinct h,
    injects Q (h.join P O) l.highOut s.highOut a,k,
    injects (l.tags.copies h O) D l.highIn s.highIn j⟩)

theorem internal [Narrow μ] [SmallFrame R] : Possible (fun e => (R.run.filter e).seen s.endMark →
    ∀ h : Good R e, ∀ [Material.Sets (R.V e)], Family R e → Input h x y →
    Material.Five (h.read.see x) (h.read.see y) (h.sort true) (h.sort false)) := by
  apply (s.inspect.and s.dialogue).map
  rintro e ⟨l,k⟩ u h _ fam d
  obtain ⟨L,B,v,b⟩ := k u
  exact s.five fam d l u v b

end Pair
end Frame
end Suborder
end Setup
end
end DiagramStage.Construction
open DiagramStage.Construction.Setup.Suborder.Frame
#print axioms Pair.internal
