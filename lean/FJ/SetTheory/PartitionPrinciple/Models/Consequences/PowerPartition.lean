import FJ.SetTheory.PartitionPrinciple.Models.Consequences.CardinalSums
import FJ.SetTheory.PartitionPrinciple.Models.Consequences.FirstUncountable
import FJ.SetTheory.PartitionPrinciple.Cardinals.Amplification

/-! Theorem A in the selected well-founded model. CH suffices here.
The original label sets also have the full classification, independently
of the enlargement used for the partition of P(ω₁). -/

namespace DiagramStage.Construction
open DiagramForcing CountableGround Event
open Setup.Suborder.Frame Material.Cardinals
noncomputable section
variable [ArraySize] [ClosedRows ArraySize.K] {N : Type 1} {S : Setup ArraySize.K N}

theorem powerStreams :
    Size (ArraySize.K → Prop) (GroundOmega → ArraySize.K → Prop) :=
  Bits.pack (Pairing.ofCapacity _) (Capacity.numbers.via ULift.down
    (fun _ _ e => congrArg ULift.up e)) (Size.same _)

theorem firstPartition (R : Setup.Suborder.Frame S) [Setup.Suborder.Frame.SmallFrame R]
    (j : Size ArraySize.K GroundOmegaOne)
    (i : Size GroundOmegaOne ArraySize.K) :
    Possible (fun e => ∀ h : Good R e, Family R e →
      ∀ [Material.Sets (R.V e)] [Material.Pairing (R.V e)] [Base (R.V e)],
      FirstUncountable (Stream.naturals h) (Old.successor h GroundOmega) ∧
      ∃ Y, PartitionOnPower (Old.successor h GroundOmega) Y (Stream.naturals h)) := by
  apply ((Old.omegaOne R).and ((Old.transfer R GroundOmega).and
    ((Old.le R i).and ((Old.le R j).and ((Alphabet.ready R).and
    ((Old.longPower R (Pairing.ofCapacity ArraySize.K) (Size.same _)).and
    ((Old.stable R powerStreams).and (R.countablePowers.and R.cardinalBasis)))))))).map
  rintro e ⟨v,g,b,c,a,l,w,d,q⟩ h f _ _ _
  have k := q h f
  obtain ⟨u,_,_,t⟩ := l h f k
  have r : Alphabet.carrier h ≈ₛ Old.successor h GroundOmega :=
    Same.trans ⟨b h,c h⟩ (g h)
  have y : Doubles (Alphabet.carrier h) := by
    apply Material.embeds.trans _ (a.square h)
    refine double ((h.read.hasNumber a.base _).mpr ⟨_,a.head,rfl⟩)
      ((h.read.hasNumber a.base _).mpr ⟨_,a.next,rfl⟩) ?_
    intro z
    exact Nat.zero_ne_one (Classical.choose_spec (Size.nat (M:=ArraySize.K))
      (h.read.num_inj a.base.toDigits a.head a.next z))
  exact ⟨v h,amplifyPower k (v h).naturals r y u t (w h) ((d h f).2 true)⟩

end
end DiagramStage.Construction

namespace ChoiceProofs
open DiagramStage.Construction CountableGround Event
open Material.Cardinals

/-- Theorem A, with a literal first uncountable ordinal. The hypotheses
refer only to arithmetic in the choice ground, not to the extension. -/
theorem powerPartition [GroundCH] :
    ∃ (V : Type 2) (_l : Material.Language V) (_s : Material.Sets V) (_z : Base V),
      Closure.Bound Nat V ∧ WellFounded (fun x y : V => x ∈ y) ∧ Material.ZF V ∧
      Material.PP V ∧ ¬Material.FB V ∧ Material.ChoiceWO V ∧ MemberChoice V ∧
      ∃ o K Y : V, FirstUncountable o K ∧ PartitionOnPower K Y o ∧
      ∃ B H W : V, Material.BadPartition B H ∧ Classification B H W := by
  letI := ArraySize.first
  let S : Setup ArraySize.K (AboveSize ArraySize.K) :=
    setup ArraySize.calendar (AboveSize.increase (Pairing.ofCapacity ArraySize.K))
  let R := Setup.Suborder.frame S
  obtain ⟨e,b,h,⟨z,⟨p⟩,⟨s⟩⟩,f,a,k,j,t,y⟩ := Possible.sample (Classical.choice R.initial)
    (R.good.and (R.zf.and (R.family.and (R.sumFailure.and (R.cardinalBasis.and
      (R.memberChoice.and (R.sumLaws.and (firstPartition R (Size.same _) (Size.same _)))))))))
  letI := s
  letI := p
  letI : Base (R.V e) := ⟨z⟩
  have w := t h f
  obtain ⟨v,Y,m⟩ := y h f
  exact ⟨R.V e,inferInstance,s,inferInstance,Setup.Suborder.Frame.countable h b,
    R.foundation e,z,(k h f).pp,a,(k h f).ac,j h f,_,_,Y,v,m,_,_,_,(k h f).partition,w⟩

end ChoiceProofs

#print axioms ChoiceProofs.powerPartition
