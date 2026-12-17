import FJ.SetTheory.PartitionPrinciple.Models.Consequences.Conclusions
import FJ.SetTheory.PartitionPrinciple.Forcing.Ground.ClosedSuccessor

/-! The main conclusions with no hypothesis on the ground continuum. We
retain the actual first uncountable ordinal, but do not prescribe ω₂
as the common width. The smaller parameters of §16 give that refinement. -/

namespace ChoiceProofs
open DiagramStage.Construction CountableGround Event
open Setup.Suborder.Frame Material.Cardinals

def MainModel (V : Type 2) [Material.Language V] : Prop :=
  ∃ (_s : Material.Sets V) (_p : Material.Pairing V) (_z : Base V),
      Closure.Bound Nat V ∧ WellFounded (fun x y : V => x ∈ y) ∧ Material.ZF V ∧
      Material.PP V ∧ ¬Material.FB V ∧ Material.ChoiceWO V ∧ MemberChoice V ∧
      ∃ o K W H : V, MainConclusions o K W H

attribute [local instance] ArraySize.first

local instance extraColumns : Columns Paper.Extra where
  toCapacity := inferInstance
  length := Paper.oneInExtra

local instance : WideColumns Paper.Extra :=
  ⟨Paper.Lists,inferInstance,Paper.oneInLists,AboveSize.tooLarge _,Size.same _⟩

noncomputable abbrev extraFrame := Setup.Suborder.unrestricted (Paper.diagrams Paper.Lists)

theorem mainEvent :
    Possible (fun e : State extraFrame.Pos extraFrame.I =>
      Closure.Bound Nat (Subtype e.act) → MainModel (extraFrame.V e)) := by
  let R := extraFrame
  have b : Old.RowCount Paper.Extra GroundOmegaOne Paper.Extra :=
    fun _ t => Paper.shortBound t
  have data := (Alphabet.ready R).and ((Old.transfer R GroundOmega).and
    ((Old.omegaOne R).and ((Old.diagramWidth R).and (Old.powerUpper R b))))
  apply Possible.map (R.good.and (R.zf.and (R.family.and (R.sumFailure.and
    (R.cardinalBasis.and (R.memberChoice.and (R.controlled.and
    (R.countablePowers.and data))))))))
  rintro e ⟨h,⟨z,⟨p⟩,⟨s⟩⟩,f,a,k,j,l,t,ready,ord,first,wd,up⟩ bound
  letI := s
  letI := p
  letI : Base (R.V e) := ⟨z⟩
  have basis := k h f
  have cnt := (t h f).2
  have parents := (wd h f).1
  have small (i : Bool) := sub_le (ready.contains h f i)
  have width : Width (Material.Sets.power (Alphabet.carrier h)) (Old.carrier h Paper.Extra) :=
    ⟨parents.wo,parents.le.trans (small true),up h⟩
  have same := (fullPower basis (small false) width).mpr (parents.le.trans basis.hb)
  have eq := ord h
  have move : Material.Sets.power (Alphabet.carrier h) ≈ₛ
      Material.Sets.power (Old.successor h GroundOmega) :=
    ⟨powerLe eq.fwd,powerLe eq.bwd⟩
  obtain ⟨Y,_,law⟩ := transferConclusions (first h) ((small true).trans move.fwd)
    parents (move.symm.trans same) basis (l h f) (cnt true) (cnt false) eq (ready.laws h f basis)
  exact ⟨s,p,inferInstance,countable h bound,R.foundation e,z,basis.pp,a,basis.ac,j h f,
    _,_,_,Y,law⟩

theorem mainTheorems :
    ∃ (V : Type 2) (_l : Material.Language V) (_s : Material.Sets V) (_p : Material.Pairing V)
      (_z : Base V),
      Closure.Bound Nat V ∧ WellFounded (fun x y : V => x ∈ y) ∧ Material.ZF V ∧
      Material.PP V ∧ ¬Material.FB V ∧ Material.ChoiceWO V ∧ MemberChoice V ∧
      ∃ o K W H : V, MainConclusions o K W H := by
  obtain ⟨e,b,f⟩ := Possible.sample (Classical.choice extraFrame.initial) mainEvent
  exact ⟨extraFrame.V e,inferInstance,f b⟩

#print axioms mainTheorems

end ChoiceProofs
