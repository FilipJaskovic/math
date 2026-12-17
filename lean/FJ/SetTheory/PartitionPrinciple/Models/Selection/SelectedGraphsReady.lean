import FJ.SetTheory.PartitionPrinciple.Models.Selection.SelectedRoom

/-! The five graph tests, the list of new labels, and the
wellorder for the small case concern one fixed pair of names. -/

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

structure Inspected (e : State R.D R.I) : Prop where
  index : has e s.j
  tags : Doubles R e
  words : Lexicon m e
  small : Bounded.Ready (R:=R) s.a.dia e
  outside : s.Outside e
  lowOut : Prepared s.inventory.bits (wordName m) s.inventory.main.lowOut e
  lowIn : Prepared s.inventory.bits point s.inventory.main.lowIn e
  highOut : Prepared s.inventory.bits (wordName m) s.inventory.main.highOut e
  highIn : Prepared s.inventory.bits twin s.inventory.main.highIn e
  other : Prepared s.inventory.more point s.inventory.other e

theorem inspect : Possible s.Inspected := by
  let Y := s.inventory
  have v := (prepareLines Y.bits (wordName m) Y.main.lowOut).and
    (prepareLines Y.bits point Y.main.lowIn)
  have w := (prepareLines Y.bits (wordName m) Y.main.highOut).and
    ((prepareLines Y.bits twin Y.main.highIn).and (prepareLines Y.more point Y.other))
  have z := (Possible.haveAt s.j).and (R.doubles.and (lexicon s.pin))
  apply (z.and (((Bounded.prepare (R:=R) s.a.dia).and s.prepareOutside).and (v.and w))).map
  rintro e ⟨⟨i,k,l⟩,⟨d,o⟩,⟨u,v⟩,w,t,a⟩
  exact ⟨i,k,l,d,o,u,v,w,t,a⟩

end Pair
end Frame
end Suborder
end Setup
end
end DiagramStage.Construction
open DiagramStage.Construction.Setup.Suborder.Frame
#print axioms Pair.inspect
