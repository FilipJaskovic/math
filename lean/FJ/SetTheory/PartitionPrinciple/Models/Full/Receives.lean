import FJ.SetTheory.PartitionPrinciple.Models.Wide.Retain

/-! Transfer an open comparison to the selected material universe.
The graph has the original diagram as support. All binary and diagram
decisions used to evaluate it occur at retained coordinates. -/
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


open Ground


variable {W : Type 1} [Action (H q) W]
    {B : DiagramForcing.Basis (H q) R.I ArraySize.K}
    {X : B.Trial → Tokens (Above q) W} {Y : B.Trial → Above q → R.I → Prop}
    {f : B.Trial → Above q → W → R.I → Prop}

def Receives (B : DiagramForcing.Basis (H q) R.I ArraySize.K)
    (X : B.Trial → Tokens (Above q) W) (Y : B.Trial → Above q → R.I → Prop)
    (w : W → R.Point) (e : State R.D R.I) :=
  ∀ h : Good R e, ∀ t : B.Trial, t.val = e.F → ∀ A Z : R.V e → Prop,
    Decodes h (X t) w A → Decodes h (Tokens.simple (Y t)) point Z →
    ∃ g, Material.Injection A Z g

theorem openInjection (a : B.Valid X Y f) (w : W → R.Point)
    (o : ∀ i, R.names.old (w i)) (m : ∀ g : H q, ∀ i, move g.val (w i) ≈ₜ w (g • i)) :
    Possible (Receives (R:=R) B X Y w) := by
  have b := prepareLines (R:=R) (fun z : B.Below => z.val) w (B.openGraph f)
  have k := translated (R:=R) (A:=B) w o m (B.decides f)
  apply ((openCheck (R:=R) a).and b).map
  exact fun _ ⟨u,l⟩ _ t e _ _ d p => ⟨_,injectsAt d p l k (u t e)⟩

end Frame
end Suborder
end Setup
end
end DiagramStage.Construction
