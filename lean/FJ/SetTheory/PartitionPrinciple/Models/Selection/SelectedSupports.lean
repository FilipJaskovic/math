import FJ.SetTheory.PartitionPrinciple.Models.Selection.SelectedProjection

/-! Combine a finite list of supports into a single diagram.
The larger diagram only has to contain their labels. -/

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


omit [ArraySize] [Columns μ] in
theorem mergeList (t : List R.Pos) : ∃ b : R.Pos, ∀ g : R.G, R.board.Fix b g →
    ∀ r ∈ t, R.board.Fix r g := by
  induction t with
  | nil => exact ⟨Classical.choice R.init,by simp⟩
  | cons r t ih =>
    obtain ⟨p,w⟩ := ih
    obtain ⟨b,m,_,l⟩ := Presentation.merge p r
    refine ⟨b,?_⟩
    intro g k s u
    rcases List.mem_cons.mp u with rfl|y
    · exact fun i x => k _ (l i x)
    exact w g (k.under m) _ y

def fixes (p : R.Pos) (x : R.Point) :=
  ∀ g : R.G, R.board.Fix p g → move g x ≈ₜ x

omit [Columns μ] in
theorem support {x : R.Point} (h : R.names.old x) : ∃ p, fixes p x := by
  obtain ⟨t,s⟩ := Stock.fixed_of h
  obtain ⟨p,l⟩ := mergeList t
  exact ⟨p,fun g k => s g (l g k)⟩

omit [Columns μ] in
theorem commonSupport {x y : R.Point} (a : R.names.old x) (b : R.names.old y) :
    ∃ p, fixes p x ∧ fixes p y := by
  obtain ⟨p,v⟩ := support a
  obtain ⟨q,u⟩ := support b
  obtain ⟨r,l,_,k⟩ := Presentation.merge p q
  exact ⟨r,fun g t => v g (t.under l),fun g t => u g (fun i b => t i (k _ b))⟩

omit [Columns μ] in
theorem fullSupport {x : R.Point} (h : R.names.old x) (m : R.P) :
    ∃ b : R.P, m ≤ b ∧ R.isFull b.dia ∧ fixes b.dia x := by
  obtain ⟨p,v⟩ := support h
  obtain ⟨q,a,w,l⟩ := Presentation.merge m.dia p
  exact ⟨⟨q,m.bit,m.clear,fun x => R.board.mono a (m.covered x),m.thin⟩,⟨a,id⟩,w,fun g k => v g (fun i t => k _ (l i t))⟩

theorem oneMore (m : R.P) (i : R.I) : ∃ b : R.P, m ≤ b ∧ R.board.has b.dia i := by
  obtain ⟨b,t,_,_,l⟩ := R.coverBits.cover m (Bits.Extends.self _) (some i)
  exact ⟨_,t,l i rfl⟩

theorem allThreeLabels (m : R.P) (t : Option DiagramForcing.Two → R.I) :
    ∃ b : R.P, m ≤ b ∧ ∀ i, R.board.has b.dia (t i) := by
  obtain ⟨a,x,u⟩ := oneMore m (t none)
  obtain ⟨c,y,v⟩ := oneMore a (t (some .lo))
  obtain ⟨b,z,w⟩ := oneMore c (t (some .hi))
  refine ⟨b,Order.trans x (Order.trans y z),?_⟩
  rintro (_|(_|_))
  · exact R.board.mono z.dia (R.board.mono y.dia u)
  · exact R.board.mono z.dia v
  exact w

end Frame
end Suborder
end Setup
end
end DiagramStage.Construction
open DiagramStage.Construction.Setup.Suborder.Frame
#print axioms fullSupport
