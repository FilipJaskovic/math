import FJ.SetTheory.PartitionPrinciple.Models.Selection.SelectedInjection

/-! Use the translations of a list of binary clauses to obtain
a supported graph on the selected order. -/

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

variable {B W : Type 1} {T : Lines (R:=R) q B W} {bits : B → Bin R.I} {w : W → R.Point}


variable {A : DiagramForcing.Basis (H q) R.I ArraySize.K}

instance standardOn (q : R.Pos) : Action (H (R:=R) q) (Above q) :=
  inferInstanceAs (Action (H (R:=R) q) (Above (D:=R.D) q))

instance standardAct (q : R.Pos) : OrderedAction (H (R:=R) q) (Above q) :=
  inferInstanceAs (OrderedAction (H (R:=R) q) (Above (D:=R.D) q))

theorem translated [Action (H q) W] (w : W → R.Point) (a : ∀ x, R.names.old (w x))
    (m : ∀ g : H q, ∀ x, move g.val (w x) ≈ₜ w (g • x))
    (T : Lines (R:=R) q A.Below W) :
    (picture (fun b : A.Below => b.val) w (Ground.Fixing.translateLabels (H q) T)).Supported q where
  first _ _ := a _
  second _ _ := pointOld _
  shift g k := by
    let f : H q := ⟨g,k⟩
    rintro ⟨r,u,b,i⟩ z
    exact ⟨(f • r,f • u,f • b,f • i),(Ground.Fixing.labels_fixed T f b r u i).mpr z,
      (ProductName.position_move (B:=A) (fixing q) f b r).symm,m f u,moveBadge g i⟩

theorem translatedPoint (T : Lines (R:=R) q A.Below R.I) :
    (picture (fun b : A.Below => b.val) point (Ground.Fixing.translateLabels (H q) T)).Supported q :=
  translated point pointOld (fun g i => moveBadge g.val i) T

end Frame
end Suborder
end Setup
end
end DiagramStage.Construction
open DiagramStage.Construction.Setup.Suborder.Frame
#print axioms translatedPoint
