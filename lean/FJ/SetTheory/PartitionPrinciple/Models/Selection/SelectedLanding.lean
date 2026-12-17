import FJ.SetTheory.PartitionPrinciple.Models.Selection.SelectedRead

/-! A local dense requirement on diagrams may depend on the
entire binary array. Keep an actual labelled witness to it for
each active value of the parameters. -/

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


variable {r s : Above q}

theorem land [Narrow μ] [SmallFrame R] (r : Above q) (T : Sheet R.I → Above q → R.I → Prop) :
    Possible (fun e : State R.Pos R.I =>
      (Event.down e.d).seen r.val → DenseHere r (fun t => ∃ i, T e.F t i) →
      ∃ s, here e s ∧ ∃ i, has e i ∧ T e.F s i) := by
  letI := Narrow.closed (μ:=μ)
  let U (F : Sheet R.I) (t : R.Pos) := ∃ s : Above q, s.val = t ∧ ∃ i, T F s i
  have seen : Possible (fun e : State R.Pos R.I =>
      ∃ t, e.d.seen t ∧ Basis.testAt (U e.F) t) := by
    exact Certified.diagram (Narrow.small.under R.posSize) (U:=fun F => Basis.testAt (U F))
      (fun F t => Basis.dense_test t (U F) _ Order.rfl)
  apply (seen.and (Possible.keeps.and ((aboveTest q).and
    (Possible.each fun t : Above q => Possible.bySheet (Narrow.small.under R.sizeI) (U:=fun F => T F t))))).map
  rintro e ⟨⟨t,d,⟨s,rfl,g⟩|n⟩,v,p,k⟩ z a
  · exact ⟨s,⟨v _ d,Event.old d⟩,k _ ((p s).mpr (v _ d)) g⟩
  obtain ⟨u,_,b,c⟩ := (Event.down e.d).common _ _ z (Event.old d)
  obtain ⟨s,l,h⟩ := a ⟨u,Order.trans r.over b⟩ b
  exact (n _ (Order.trans c l) ⟨s,rfl,h⟩).elim

end Frame
end Suborder
end Setup
end
end DiagramStage.Construction
open DiagramStage.Construction.Setup.Suborder.Frame
#print axioms land
