import FJ.SetTheory.PartitionPrinciple.Models.Consequences.Preservation
import FJ.SetTheory.PartitionPrinciple.Models.Consequences.PowerPartition

/-! The model with binary rows of length ω₁ and diagrams of size ω₂.
The scale and the obstruction to an injection are independent of the
local comparison arguments. -/
namespace Material.Cardinals
open Language Sets
noncomputable section
universe u
variable {V : Type u} [Language V] [Sets V]

structure PowerScale (o K W B H : V) : Prop where
  first : FirstUncountable o K
  second : NextOrdinal K W
  width : Width (power K) W
  parents : Width H W
  seed : Seed B
  small : H ≼ power K
  large : B ≼ power K
  projection : ∃ r, Maps (el B) (el H) r ∧ Onto (el H) r
  gap : ¬B ≼ H ⊗ H

namespace PowerScale
variable {o K W B H : V} (s : PowerScale o K W B H)
include s

theorem unordered [Base V] : ¬WO B := fun b =>
  s.gap ((s.width.bound b s.large).trans (s.parents.le.trans (diagonal H)))

theorem full [Base V] (b : Basis B H) : power K ≈ₛ B :=
  (fullPower b s.large s.width).mpr (s.parents.le.trans b.hb)

theorem classify [Base V] (b : Basis B H) (l : LargeFibre B H)
    (p : functions o H ≈ₛ H) : ∃ Y, OnPower K Y W o :=
  realizeOnPower b l s.parents s.large s.width (le_refl W) s.first.naturals p

end PowerScale
end
end Material.Cardinals

namespace DiagramStage.Construction
open DiagramForcing CountableGround Event
open Setup.Suborder.Frame Material.Cardinals
noncomputable section
variable [ArraySize] {μ N : Type 1} [DiagramStage.Index μ] [Columns μ] {S : Setup μ N}

theorem scale [GroundCH] [PowerBound μ] [Capacity ArraySize.K] (R : Setup.Suborder.Frame S)
    (k : Size GroundOmegaOne ArraySize.K) (j : Size ArraySize.K GroundOmegaOne)
    (v : Size GroundOmegaTwo μ) (w : Size μ GroundOmegaTwo)
    (r : Size μ (ArraySize.K → Prop)) :
    Possible (fun e => ∀ h : Good R e, Family R e →
      ∀ [Material.Sets (R.V e)] [Base (R.V e)],
      PowerScale (Stream.naturals h) (Old.successor h GroundOmega)
        (Old.successor h GroundOmegaOne) (h.sort false) (h.sort true)) := by
  have l := (Old.omegaOne R).and ((Old.nextOrdinal R k).and
    ((Old.transfer R GroundOmega).and (Old.transfer R GroundOmegaOne)))
  have b := ((Old.le R k).and (Old.le R j)).and
    (((Old.le R v).and (Old.le R w)).and ((Old.le R r).and
    (Old.le R (PowerBound.power (μ:=μ)))))
  have t := (Old.powerWidth R (Pairing.ofCapacity ArraySize.K) (Size.same _)).and
    ((Old.positions R).and ((Alphabet.ready R).and (R.seed.and (Conflict.trials R))))
  apply (l.and (b.and t)).map
  rintro e ⟨⟨o,q,i,d⟩,⟨⟨k₁,k₂⟩,⟨w₁,w₂⟩,m,n⟩,u,c,a,s,z⟩ h f _ _
  have x : Alphabet.carrier h ≈ₛ Old.successor h GroundOmega :=
    Same.trans ⟨k₁ h,k₂ h⟩ (i h)
  have y : Old.carrier h μ ≈ₛ Old.successor h GroundOmegaOne :=
    Same.trans ⟨w₁ h,w₂ h⟩ (d h)
  have pw := ((u h).move ⟨powerLe x.fwd,powerLe x.bwd⟩).replace
    ((show Old.carrier h (ArraySize.K → Prop) ≈ₛ Old.carrier h μ from ⟨m h,n h⟩).trans y)
  have p (i : Bool) := (sub_le (a.contains h f i)).trans (powerLe x.fwd)
  exact ⟨o h,(q h).replace (i h),pw,
    ⟨pw.wo,y.bwd.trans (c h f),fun o b => pw.bound o (b.trans (p true))⟩,
    s h f,p true,p false,⟨_,h.projection f,GoodOnto h f⟩,
    Material.untagGap (h.projection f) (Conflict.excludes h f z)⟩

end
end DiagramStage.Construction

namespace ChoiceProofs
open DiagramStage.Construction CountableGround Event
open Material.Cardinals

/-- The actual two cardinal parameters used in §16. The wellordered
width and the failure of the square bound are obtained in one model. -/
theorem powerScale [GroundCH] (g : GroundCH.next) :
    ∃ (V : Type 2) (_l : Material.Language V) (_s : Material.Sets V) (_z : Base V),
      Closure.Bound Nat V ∧ WellFounded (fun x y : V => x ∈ y) ∧ Material.ZF V ∧
      ∃ o K W B H : V, PowerScale o K W B H := by
  letI := ArraySize.first
  letI : Columns GroundOmegaTwo := {
    toCapacity := inferInstance
    length := Paper.oneInTwo }
  letI : PowerBound GroundOmegaTwo := ⟨Paper.twoInPower⟩
  let R := Setup.Suborder.frame Paper.selected
  obtain ⟨e,b,h,⟨z,_,⟨s⟩⟩,f,p⟩ := Possible.sample (Classical.choice R.initial)
    (R.good.and (R.zf.and (R.family.and
      (scale R (Size.same _) (Size.same _) (Size.same _) (Size.same _) g))))
  letI := s
  letI : Base (R.V e) := ⟨z⟩
  exact ⟨R.V e,inferInstance,s,inferInstance,Setup.Suborder.Frame.countable h b,
    R.foundation e,z,_,_,_,_,_,p h f⟩

end ChoiceProofs

#print axioms ChoiceProofs.powerScale
#print axioms Material.Cardinals.PowerScale.classify
