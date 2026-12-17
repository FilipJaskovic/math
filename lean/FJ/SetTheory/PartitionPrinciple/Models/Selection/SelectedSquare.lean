import FJ.SetTheory.PartitionPrinciple.Models.Selection.SelectedParentPairs

/-! The third set of clauses in the comparison at a parent codes
an ordered pair of parents by a single parent. -/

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


def contracts (R : Frame S) (e : State R.D R.I) :=
  ∀ h : Good R e, Family R e → ∀ [Material.Sets (R.V e)],
    Material.embeds (Material.Sets.prod (h.sort true) (h.sort true)) (h.sort true)

namespace Parent
variable {c : Bin R.I} (s : Parent j p c)

theorem contracted :
    Possible (fun e => (R.run.filter e).seen s.endMark → contracts R e) := by
  let A := s.sets.basis (a:=s.a) rfl
  have a := openInjection (s.rules.validParents A (two μ) two_inj) coupled coupledOld coupledShift
  apply (a.and R.duos).map
  rintro e ⟨l,n⟩ ⟨v,t⟩ h f _
  have hs := h.parents f (q:=s.q) t
  obtain ⟨_,g⟩ := l h ⟨e.F,1,v⟩ rfl _ _ (n.product h hs) hs
  exact g.cleaned
end Parent

theorem inhabits (R : Frame S) : ∃ j : R.I, j.1 = true := by
  obtain ⟨p,_,t,_,_⟩ := R.wide (Classical.choice R.initial) (emptyBits R.I ArraySize.K) none
  obtain ⟨_,_,_,j,a,_⟩ := freshParent t
  exact ⟨j,a⟩

theorem square (R : Frame S) : Possible (contracts R) := by
  obtain ⟨j,v⟩ := R.inhabits
  let s (m : R.P) := Classical.choice (atParent v (Columns.length (μ:=μ)) m.bits m.dia)
  have l (m : R.P) : m ≤ (s m).endMark := by
    apply Order.trans (b:=(s m).a) _ (enlargeLe (Tile.Along.below (s m).placed))
    have a : m.bits.Extends (s m).a.bits := by rw [(s m).bits]; exact Bits.Extends.self _
    exact ⟨(s m).prev,fun v => a _ _ _ v⟩
  exact (hitImage (fun m => (s m).endMark) l).under fun m => (s m).contracted

theorem inhabited (R : Frame S) : Possible (fun e => ∀ h : Good R e, Family R e →
    ∃ z, z ∈ h.sort true) := by
  obtain ⟨j,t⟩ := R.inhabits
  apply (Possible.haveAt j).map
  intro e u h f
  exact ⟨_,(h.onSide f _ _).mpr ⟨j,u,t,rfl⟩⟩

end Frame
end Suborder
end Setup
end
end DiagramStage.Construction
open DiagramStage.Construction.Setup.Suborder.Frame
#print axioms square
