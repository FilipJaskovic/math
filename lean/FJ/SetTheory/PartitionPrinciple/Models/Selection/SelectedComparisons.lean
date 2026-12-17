import FJ.SetTheory.PartitionPrinciple.Models.Full.Receives
import FJ.SetTheory.PartitionPrinciple.Models.CountableGround.ConstantFibre
import FJ.SetTheory.PartitionPrinciple.Models.Selection.SelectedAdults

/-! Realize the two injections for a prescribed parent in the
very same model as the projection. -/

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


def compared (j : R.I) (e : State R.D R.I) :=
  ∀ h : Good R e, Family R e → has e j →
    ∃ x y, Material.Injection (Material.el (h.sort true))
        (fun z => Material.edge h.parent z (h.labAt j)) x ∧
      Material.Injection (fun z => Material.edge h.parent z (h.labAt j))
        (Material.el (h.sort true)) y

namespace Parent
variable {c : Bin R.I} (s : Parent j p c)
def endMark : R.P := enlarge s.a s.q (Tile.Along.below s.placed)

theorem verified :
    Possible (fun e => (R.run.filter e).seen s.endMark → compared j e) := by
  let A := s.sets.basis (a:=s.a) rfl
  let support := fixedFibre (κ:=ArraySize.K) s.held
  letI := s.length.fitsRows
  obtain ⟨x,y⟩ := Frame.exact (κ:=ArraySize.K) s.q j
  obtain ⟨w,z⟩ := s.rules.validFibre A support x y
    (available (a:=s.a) s.held s.side) (avoids s.held _)
  have a := openInjection w point pointOld (fun g i => moveBadge g.val i)
  have b := openInjection z point pointOld (fun g i => moveBadge g.val i)
  apply (a.and b).map
  rintro e ⟨l,n⟩ ⟨v,t⟩ h f u
  have hs := h.parents f (q:=s.q) t
  have cs := h.children f t u
  let row : A.Trial := ⟨e.F,1,v⟩
  obtain ⟨d,dd⟩ := l h row rfl _ _ hs cs
  obtain ⟨r,rr⟩ := n h row rfl _ _ cs hs
  exact ⟨d,r,dd,rr⟩

end Parent

theorem compareAt (side : j.1 = true) : Possible (compared j) := by
  let s (m : R.P) := Classical.choice (atParent side (Columns.length (μ:=μ)) m.bits m.dia)
  have l (m : R.P) : m ≤ (s m).endMark := by
    apply Order.trans (b:=(s m).a) _ (enlargeLe (Tile.Along.below (s m).placed))
    have a : m.bits.Extends (s m).a.bits := by rw [(s m).bits]; exact Bits.Extends.self _
    exact ⟨(s m).prev,fun v => a _ _ _ v⟩
  exact (hitImage (fun m => (s m).endMark) l).under fun m => (s m).verified

end Frame
end Suborder
end Setup
end
end DiagramStage.Construction
open DiagramStage.Construction.Setup.Suborder.Frame
#print axioms compareAt
