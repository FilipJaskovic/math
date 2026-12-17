import FJ.SetTheory.PartitionPrinciple.Models.Wide.Alternatives

/-! Meet the tests at an arbitrary pair of retained names and
apply the internal seed theorem to recover unrestricted PP. -/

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


/-- The short enumeration suffices on a small frame. At the next
cardinal the orbit argument applies to the entire order. -/
class Regime (R : Frame S) : Prop where
  cases : (Narrow μ ∧ SmallFrame R) ∨ WideColumns μ

instance [SmallFrame R] [Narrow μ] : Regime R := ⟨.inl ⟨inferInstance,inferInstance⟩⟩
instance [WideColumns μ] : Regime R := ⟨.inr inferInstance⟩

def succeeds (x y : R.Point) (e : State R.D R.I) :=
  ∀ h : Good R e, ∀ [Material.Sets (R.V e)], Family R e → Input h x y →
    Material.Five (h.read.see x) (h.read.see y) (h.sort true) (h.sort false)

theorem handles [Regime R] {x y : R.Point} (u : R.names.old x) (v : R.names.old y) :
    Possible (succeeds x y) := by
  let s (m : R.P) := Classical.choice (Pair.existsAt (Columns.length (μ:=μ))
    (inputPinned u v) (inputChild x y) m.dia m.bits)
  have l (m : R.P) : m ≤ (s m).endMark :=
    ⟨Order.trans (s m).oldD (Order.trans (s m).le₁ (s m).over),fun t => (s m).oldK _ _ _ t⟩
  apply (hitImage (fun m => (s m).endMark) l).under
  intro m
  rcases Regime.cases (R:=R) with ⟨a,b⟩|a
  · exact (s m).internal
  exact (s m).wideInternal

theorem alternatives (R : Frame S) [Regime R] : Possible (fun e => ∀ h : Good R e, Family R e →
    ∀ [Material.Sets (R.V e)], Material.Alternatives (h.sort false) (h.sort true)) := by
  have a : Possible (fun e => ∀ x, Used R.names e x →
      ∀ y, Used R.names e y → succeeds x y e) :=
    liftName fun _ u => liftName fun _ v => handles u v
  apply a.map
  intro e t h f _ X Y sub p
  obtain ⟨x,u,rfl⟩ := h.read.total X
  obtain ⟨y,v,rfl⟩ := h.read.total Y
  exact t x u y v h f ⟨f.located,u,v,sub,p⟩

theorem reversal (R : Frame S) [Regime R] :
    Possible (fun e => ∀ [Material.Sets (R.V e)] [Material.Pairing (R.V e)], Material.PP (R.V e)) := by
  apply (R.good.and (R.family.and (R.seed.and R.alternatives))).map
  rintro e ⟨h,f,k,l⟩ _ _
  obtain ⟨_,a,b⟩ := Material.Pairing.merge (h.sort true) (h.sort false)
  exact Material.pp (k h f) ((l h f).localCodes a b (h.apart f))

end Frame
end Suborder
end Setup
end
end DiagramStage.Construction
open DiagramStage.Construction.Setup.Suborder.Frame
#print axioms alternatives
#print axioms reversal
