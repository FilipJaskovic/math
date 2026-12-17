import FJ.SetTheory.PartitionPrinciple.Models.Selection.SelectedDemand

/-! Either some member of the list can receive no answer, or the
labels on one diagram supply answers densely for the whole list.
The list may have arbitrary ground cardinality. -/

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

variable {A : Type 1} {x : R.Point} {m : R.P}
namespace Pool
open Ground


def impossible (x : R.Point) (a : A) (m : R.P) :=
  ∀ t, m ≤ t → ∀ i, ¬(request x a i).holds t
def resolved (A : Type 1) (x : R.Point) (m : R.P) :=
  (∃ a : A, impossible x a m) ∨ ∀ a : A, DenseHere m (Hit R.board m.dia (request x a))

theorem resolves (A : Type 1) (u : R.names.old x) : dense (resolved A x) := by
  intro r
  by_cases k : ∃ m, r ≤ m ∧ ∃ a : A, impossible x a m
  · obtain ⟨m,s,t⟩ := k
    exact ⟨m,s,.inl t⟩
  obtain ⟨b,z,f,h⟩ := fullSupport u r
  obtain ⟨q,t,v⟩ := Presentation.repeatAt f
  let m : R.P := ⟨q,b.bit,b.clear,fun x => R.board.mono t (b.covered x),b.thin⟩
  have l : r ≤ m := Order.trans z (show b ≤ m from ⟨t,id⟩)
  refine ⟨m,l,.inr fun a => uniformMeet R.coverBits Capacity.large t
    v Order.rfl (keeps a h) ?_⟩
  intro d w
  apply Classical.byContradiction
  intro n
  exact k ⟨d,Order.trans l w,a,fun s g i j => n ⟨s,g,i,j⟩⟩

def offered (A : Type 1) (x : R.Point) (m : R.P) (e : State R.Pos R.I) :=
  (∃ a : A, has e a ∧ impossible x a m) ∨
    ∀ a : A, has e a → ∃ i, has e i ∧ R.board.has m.dia i ∧
      Basis.reads (R.run.filter e) (request x a i)

theorem offer (u : resolved A x m) : Possible (fun e =>
    (R.run.filter e).seen m → offered A x m e) := by
  rcases u with t|s
  · exact (Possible.choose t).map fun _ v _ => .inl v
  have t (a : A) := (encounter (s a)).and (Possible.each (D:=R.Pos) (I:=R.I)
    fun b => Possible.given fun r : Hit R.board m.dia (request x a) b => Possible.choose r)
  apply (Possible.each t).map
  intro e k l
  right
  intro a n
  obtain ⟨z,d⟩ := k a n
  obtain ⟨b,v,g,r⟩ := z l
  obtain ⟨i,j,y,o⟩ := d _ v r
  exact ⟨i,j,y,b,g,o⟩

theorem decisions (A : Type 1) (u : R.names.old x) : Possible (fun e =>
    ∃ m, has e m ∧ (R.run.filter e).seen m ∧ offered A x m e) := by
  apply ((R.run.meet _ (resolves A u)).and
    (Possible.each fun _ => Possible.given fun h => offer (A:=A) (x:=x) h)).map
  exact fun _ ⟨⟨m,d,t,v⟩,w⟩ => ⟨m,d,t,w m d v t⟩

end Pool
end Frame
end Suborder
end Setup
end
end DiagramStage.Construction
open DiagramStage.Construction.Setup.Suborder.Frame
#print axioms Pool.decisions
