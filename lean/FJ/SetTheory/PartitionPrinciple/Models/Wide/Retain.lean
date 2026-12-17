import FJ.SetTheory.PartitionPrinciple.Models.Wide.OpenGraph
import FJ.SetTheory.PartitionPrinciple.Models.Selection.SelectedEquivariance

/-! Meet a separate binary test for each retained input. No enumeration
of all diagram vertices by the binary row length is needed. -/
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


variable {W : Type 1} [Action (H q) W]
    {B : DiagramForcing.Basis (H q) R.I ArraySize.K}
    {X : B.Trial → Tokens (Above q) W} {Y : B.Trial → Above q → R.I → Prop}
    {f : B.Trial → Above q → W → R.I → Prop}

omit [Columns μ] in
theorem realizeTest (P : B.Trial → Prop)
    (l : ∀ c : Bin R.I, ∃ d, c.Extends d ∧ B.onAll d P) :
    Possible (fun e : State R.D R.I => ∀ x : B.Trial, x.val = e.F → P x) := by
  let E (c : Bin R.I) := B.onAll c P
  apply (Early.get (Sum.inr E : Folder Bag R.D R.I)).usingRule
  intro u g F k
  obtain ⟨c,j,v,_⟩ := k E g l
  exact Late.fixed fun _ _ x e => v x (e.symm ▸ j)

theorem openCheck (h : B.Valid X Y f) :
    Possible (fun e : State R.D R.I => ∀ x : B.Trial, x.val = e.F →
      CheckedAt e (X x) (Y x) (sliced (fun c : B.Below => c.val) (B.openGraph f) e)) := by
  have l := Possible.each fun r => Possible.each fun w =>
    realizeTest (R:=R) (B:=B) _ (h.test r w)
  apply ((aboveTest (R:=R) q).and l).map
  intro e st x b
  have sound {r w i} (a : sliced (fun c : B.Below => c.val) (B.openGraph f) e r w i) :
      f x r w i := h.sound x (by rw [b]; exact a)
  refine ⟨fun r w d k t => ?_,fun g => h.names x (sound g),
    fun y z => h.compare x (sound y) (sound z)⟩
  have t' := st.2 r ((st.1 _).mpr d.1) w k x b t
  unfold sliced
  rw [← b]
  exact t'

end Frame
end Suborder
end Setup
end
end DiagramStage.Construction
