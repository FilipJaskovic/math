import FJ.SetTheory.PartitionPrinciple.Models.Consequences.Conclusions

/-! The two conclusions of §17 in one model, using the arithmetic of §16. -/

namespace ChoiceProofs
open DiagramStage.Construction CountableGround Event
open Material.Cardinals

/-- The conclusion for the model picked by the selection tests. -/
def Classified (V : Type 2) [Material.Language V] : Prop :=
  ∃ (_s : Material.Sets V) (_p : Material.Pairing V) (_z : Base V),
      Closure.Bound Nat V ∧ WellFounded (fun x y : V => x ∈ y) ∧ Material.ZF V ∧
      Material.PP V ∧ ¬Material.FB V ∧ Material.ChoiceWO V ∧ MemberChoice V ∧
      ∃ o K W B H Y : V, PowerScale o K W B H ∧ Basis B H ∧ LargeFibre B H ∧
        functions o H ≈ₛ H ∧ functions o B ≈ₛ B ∧ Classification B H W ∧
        Material.Sets.power K ≈ₛ B ∧ H ≈ₛ Y ∧ TheoremsAB o K W Y

section
variable [GroundCH]
attribute [local instance] ArraySize.first

local instance proofColumns : Columns GroundOmegaTwo where
  toCapacity := inferInstance
  length := Paper.oneInTwo

local instance : PowerBound GroundOmegaTwo := ⟨Paper.twoInPower⟩

local instance : WideColumns GroundOmegaTwo := ⟨GroundOmegaOne,inferInstance,Size.same _,AboveSize.tooLarge _,Size.same _⟩

noncomputable abbrev proofFrame := Setup.Suborder.unrestricted Paper.selected

theorem jointEvent (g : GroundCH.next) :
    Possible (fun e : State proofFrame.Pos proofFrame.I =>
      Closure.Bound Nat (Subtype e.act) → Classified (proofFrame.V e)) := by
  let R := proofFrame
  have data := (Setup.Suborder.Frame.Alphabet.ready R).and
    (Setup.Suborder.Frame.Old.transfer R GroundOmega)
  have arithmetic := scale R (Size.same _) (Size.same _) (Size.same _) (Size.same _) g
  apply Possible.map
    (R.good.and (R.zf.and (R.family.and (R.sumFailure.and
      (R.cardinalBasis.and (R.memberChoice.and (R.controlled.and
      (R.countablePowers.and (arithmetic.and data)))))))))
  rintro e ⟨h,⟨z,⟨p⟩,⟨s⟩⟩,f,a,k,j,l,t,d,old,ord⟩ b
  letI := s
  letI := p
  letI : Base (R.V e) := ⟨z⟩
  have scale' := d h f
  have basis := k h f
  have ctrl := l h f
  have large := ctrl.2.large basis ctrl.1.1 ctrl.1.2.1
  have cnt := (t h f).2
  obtain ⟨Y,eqY,law⟩ := scale'.conclusions basis ctrl (cnt true) (cnt false)
    (ord h) (old.laws h f basis)
  exact ⟨s,p,inferInstance,Setup.Suborder.Frame.countable h b,
    R.foundation e,z,basis.pp,a,basis.ac,j h f,_,_,_,_,_,Y,scale',basis,large,cnt true,
    cnt false,classify basis large scale'.parents,scale'.full basis,eqY,law⟩

/-- The labels, both power-set identifications, and both classifications
belong to the same model. Only the ground cardinal arithmetic is supplied. -/
theorem powerClassification (g : GroundCH.next) :
    ∃ (V : Type 2) (_l : Material.Language V) (_s : Material.Sets V) (_p : Material.Pairing V)
      (_z : Base V),
      Closure.Bound Nat V ∧ WellFounded (fun x y : V => x ∈ y) ∧ Material.ZF V ∧
      Material.PP V ∧ ¬Material.FB V ∧ Material.ChoiceWO V ∧ MemberChoice V ∧
      ∃ o K W B H Y : V, PowerScale o K W B H ∧ Basis B H ∧ LargeFibre B H ∧
        functions o H ≈ₛ H ∧ functions o B ≈ₛ B ∧ Classification B H W ∧
        Material.Sets.power K ≈ₛ B ∧ H ≈ₛ Y ∧ TheoremsAB o K W Y := by
  obtain ⟨e,b,f⟩ := Possible.sample (Classical.choice proofFrame.initial) (jointEvent g)
  exact ⟨proofFrame.V e,inferInstance,f b⟩
end

/-- The joint assertion in the introduction, including the conclusions
on arbitrary assignments, repeated powers and choice within the rows. -/
theorem theoremsAB [GroundCH] (g : GroundCH.next) :
    ∃ (V : Type 2) (_l : Material.Language V) (_s : Material.Sets V) (_p : Material.Pairing V)
      (_z : Base V),
      Closure.Bound Nat V ∧ WellFounded (fun x y : V => x ∈ y) ∧ Material.ZF V ∧
      Material.PP V ∧ ¬Material.FB V ∧ Material.ChoiceWO V ∧ MemberChoice V ∧
      ∃ o K W H : V, TheoremsAB o K W H := by
  obtain ⟨V,l,s,r,z,b,w,f,p,n,c,m,o,K,W,_,_,Y,_,_,_,_,_,_,_,_,t⟩ := powerClassification g
  exact ⟨V,l,s,r,z,b,w,f,p,n,c,m,o,K,W,Y,t⟩

end ChoiceProofs

#print axioms ChoiceProofs.theoremsAB

#print axioms ChoiceProofs.powerClassification
