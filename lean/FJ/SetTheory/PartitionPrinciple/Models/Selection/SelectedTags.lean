import FJ.SetTheory.PartitionPrinciple.Models.Selection.SelectedCandidates
import FJ.SetTheory.PartitionPrinciple.Forcing.Seed

/-! Tag a member of a name by a supporting placement and its
identity child. When two translates occur together, this one
child determines the entire placement. -/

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


namespace Register
variable {A : Type 1} {x : A → R.Point}


structure Tag (x : A → R.Point) where
  a : A
  p : R.Pos
  i : R.I
  mark : ∀ (g h : R.G) (t : R.Pos), g • p ≤ t → h • p ≤ t →
    g • i = h • i → ∀ j, R.board.has p j → g • j = h • j
  side : i.1 = false
  old : R.names.old (x a)
  fixed : fixes p (x a)

omit [Columns μ] in
theorem put (a : A) (u : R.names.old (x a)) (f : R.isFull p) (v : fixes p (x a)) :
    ∃ t : Tag x, t.a = a ∧ t.p = p := by
  obtain ⟨i,b,h⟩ := Presentation.centre f
  exact ⟨⟨a,p,i,h,b,u,v⟩,rfl,rfl⟩

omit [Columns μ] in
theorem function (t : Tag x) {g l : R.G} (a : g • t.p ≤ p) (b : l • t.p ≤ p)
    (c : g • t.i = l • t.i) : move g (x t.a) ≈ₜ move l (x t.a) := by
  have w := t.mark l g p b a c.symm
  apply move_by
  apply t.fixed
  intro i k
  have d : l • i = g • i := w _ k
  rw [Action.compose,← d,cancelAct]

omit [Columns μ] in
theorem ready (a : A) (u : R.names.old (x a)) :
    Possible (fun e : State R.Pos R.I =>
      ∃ t : Tag x, has e t ∧ t.a = a ∧ (Event.down e.d).seen t.p) := by
  let L := fun p => ∃ t : Tag x, t.a = a ∧ t.p = p
  have denseL : dense L := by
    intro r
    obtain ⟨p,k⟩ := support u
    obtain ⟨q,w,v,h⟩ := Presentation.merge r p
    exact ⟨q,w,put a u v (fun g z => k g (fun i b => z i (h _ b)))⟩
  apply ((Possible.diagram denseL).and (Possible.keeps.and
    (Possible.each fun p => Possible.given fun l : L p => Possible.choose l))).map
  rintro e ⟨⟨p,b,c⟩,u,w⟩
  obtain ⟨t,l,k,rfl⟩ := w p (u p b) c
  exact ⟨t,l,k,Event.old b⟩

end Register
end Frame
end Suborder
end Setup
end
end DiagramStage.Construction
open DiagramStage.Construction.Setup.Suborder.Frame
#print axioms Register.ready
#print axioms Register.function
