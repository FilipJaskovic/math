import FJ.SetTheory.PartitionPrinciple.Models.SelectedModelTheorem
import FJ.SetTheory.PartitionPrinciple.Models.Consequences.SequencePowers
import FJ.SetTheory.PartitionPrinciple.Models.Consequences.LargeFibre
import FJ.SetTheory.PartitionPrinciple.Models.Consequences.DiagramWidth
import FJ.SetTheory.PartitionPrinciple.Cardinals.Classification
import FJ.SetTheory.PartitionPrinciple.Cardinals.RowChoice
import FJ.SetTheory.PartitionPrinciple.Cardinals.Recode
import FJ.SetTheory.PartitionPrinciple.Models.Consequences.GroundWidth

/-! Row choice, the classification and the power laws for the two sorts
that witness failure of uniqueness in the selected countermodel. -/
namespace DiagramStage.Construction
open LiftedProbe (Order)
open HorizontalProbe (Monoid)
open DiagramStage.System (source endpt root)
open DiagramForcing DiagramSelection LocalClasses
open Ground (Above)
noncomputable section

variable [ArraySize] {μ N : Type 1} [DiagramStage.Index μ] [Columns μ]

open CountableGround.Closure
namespace Setup
variable {S : Setup μ N}
namespace Suborder

namespace Frame
variable {R : Frame S}

open CountableGround Event SymmetricTree Tree Name Event.Stage
open ProductName SymmetricTree.Stock
variable {e : State R.D R.I} {p q : R.D} {i j : R.I}


open Material.Cardinals

theorem sumLaws (R : Frame S) [Regime R] : Possible (fun e => ∀ h : Good R e, Family R e →
    ∀ [Material.Sets (R.V e)] [Material.Pairing (R.V e)] [Base (R.V e)],
    Classification (h.sort false) (h.sort true) (Old.carrier h μ)) := by
  apply (R.cardinalBasis.and (R.largeFibre.and (Old.diagramWidth R))).map
  rintro _ ⟨t,j,w⟩ h f _ _ _
  exact classify (t h f) (j h f) (w h f).1

theorem memberChoice (R : Frame S) [Regime R] : Possible (fun e => Good R e → Family R e →
    ∀ [Material.Sets (R.V e)] [Material.Pairing (R.V e)] [Base (R.V e)],
    MemberChoice (R.V e)) := by
  apply (R.cardinalBasis.and (Row.localLabels R)).map
  rintro _ ⟨t,l⟩ h f _ _ _
  exact (l h f).2.choice (l h f).1 (t h f).pp (t h f).seed

end Frame
end Suborder
end Setup
end
end DiagramStage.Construction

namespace ChoiceProofs
open DiagramStage.Construction CountableGround Event
open Material.Cardinals

/-- An externally countable well-founded model of the row choice and
cardinal sum conclusions, constructed without a model or a forcing parameter. -/
theorem cardinalSums :
    ∃ (V : Type 2) (_l : Material.Language V) (_s : Material.Sets V) (_z : Base V),
      Closure.Bound Nat V ∧ WellFounded (fun x y : V => x ∈ y) ∧ Material.ZF V ∧
      Material.PP V ∧ ¬Material.FB V ∧ Material.ChoiceWO V ∧ MemberChoice V ∧
      ∃ B H W o K T : V, Material.BadPartition B H ∧ Classification B H W ∧
        Omega o ∧ functions o H ≈ₛ H ∧ functions o B ≈ₛ B ∧ PowerLaws B H K ∧
        Width (Material.Sets.power K) T ∧ Material.Sets.power K ≈ₛ T ⊗ B ∧
        (OnPower K H W o ↔ T ≼ W) := by
  letI := ArraySize.wide
  let S : Setup ArraySize.K (AboveSize ArraySize.K) :=
    setup ArraySize.calendar (AboveSize.increase (Pairing.ofCapacity ArraySize.K))
  let R := Setup.Suborder.frame S
  obtain ⟨e,b,h,⟨z,⟨p⟩,⟨s⟩⟩,f,a,k,j,t,d,g,l,q⟩ := Possible.sample (Classical.choice R.initial)
    (R.good.and (R.zf.and (R.family.and (R.sumFailure.and
      (R.cardinalBasis.and (R.memberChoice.and (R.sumLaws.and (R.countablePowers.and
        ((Setup.Suborder.Frame.Alphabet.ready R).and (R.largeFibre.and
          (Setup.Suborder.Frame.Old.longPower R (Pairing.ofCapacity ArraySize.K)
            (Size.same _))))))))))))
  letI := s
  letI := p
  letI : Base (R.V e) := ⟨z⟩
  have w := t h f
  have m := g.laws h f (k h f)
  obtain ⟨i,_,_,v⟩ := q h f (k h f)
  exact ⟨R.V e,inferInstance,s,inferInstance,Setup.Suborder.Frame.countable h b,
    R.foundation e,z,(k h f).pp,a,(k h f).ac,j h f,_,_,_,_,_,_,(k h f).partition,w,
    (d h f).1,(d h f).2 true,(d h f).2 false,m,i,v,
    transportCriterion (k h f) (l h f) w.parents m i (d h f).1 ((d h f).2 true)⟩

end ChoiceProofs

#print axioms ChoiceProofs.cardinalSums
