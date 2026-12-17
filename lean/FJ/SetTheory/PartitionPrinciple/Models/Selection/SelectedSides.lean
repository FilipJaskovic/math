import FJ.SetTheory.PartitionPrinciple.Models.Selection.SelectedGraphs

/-! The two colour classes of labels in either symmetric model. -/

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


def side (R : Frame S) (b : Bool) := portion (fun i : R.I => i.1 = b)
  (fun _ => none) point

theorem sideOld (R : Frame S) (b : Bool) : R.names.old (R.side b) := by
  constructor
  · refine ⟨[],?_⟩
    intro g _
    apply matching.mpr
    constructor
    · rintro ⟨i,u⟩
      exact ⟨⟨g • i,(sortI g i).trans u⟩,rfl,moveBadge g i⟩
    rintro ⟨i,u⟩
    have v := moveBadge (D:=R.Pos) g (Inv.inv g • i)
    rw [undoAct] at v
    exact ⟨⟨Inv.inv g • i,(sortI _ i).trans u⟩,rfl,v⟩
  exact fun _ => pointOld _

structure Sides (R : Frame S) (e : State R.Pos R.I) : Prop where
  side : ∀ b, Used R.names e (R.side b)
  sub : ∀ b, restricts e (fun i : R.I => i.1 = b)

theorem sides (R : Frame S) : Possible (Sides R) := by
  have s : Size Nat Bool := ⟨fun b => if b then 1 else 0,
    by intro a b h; cases a <;> cases b <;> simp_all⟩
  apply (Possible.all (D:=R.Pos) (I:=R.I) s fun b =>
    (Possible.haveAt₁ (R.side b)).and (restrictTest (fun i : R.I => i.1 = b))).map
  exact fun _ a => ⟨fun i => ⟨sideOld _ _,(a i).1⟩,fun i => (a i).2⟩

namespace Good
variable (h : Good R e) (f : Sides R e)

def sort (b : Bool) := h.read.see (R.side b)

include f
theorem inSide (b : Bool) (z : R.V e) :
    z ∈ h.sort b ↔ ∃ i : R.I, has e i ∧ i.1 = b ∧ z = h.labAt i := by
  refine (h.read.part (f.sub b) (f.side b) z).trans ?_
  exact exists_congr fun i =>
    ⟨fun ⟨l,n,_,m⟩ => ⟨l,n,m⟩,fun ⟨l,n,m⟩ => ⟨l,n,trivial,m⟩⟩

end Good

end Frame
end Suborder
end Setup
end
end DiagramStage.Construction
