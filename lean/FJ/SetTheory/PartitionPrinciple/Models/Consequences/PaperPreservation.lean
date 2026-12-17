import FJ.SetTheory.PartitionPrinciple.Models.Consequences.InitialCardinals
import FJ.SetTheory.PartitionPrinciple.Models.Consequences.CardinalSums

/-! The original parameters of §4. The rows have length ω₁ and
the diagrams have size μ = (2^ℵ₀)⁺. We may prescribe any two
ground carriers before sampling. All the assertions hold together
for every retained carrier of the indicated size. -/

namespace ChoiceProofs
open DiagramStage.Construction CountableGround Event
open Setup.Suborder.Frame Material Material.Cardinals
noncomputable section
attribute [local instance] ArraySize.first

local instance paperColumns : Columns Paper.Mu where
  toCapacity := inferInstance
  length := Paper.kappaBound

local instance : WideColumns Paper.Mu :=
  ⟨Paper.Reals,inferInstance,Paper.omegaOnePairs,AboveSize.tooLarge _,Size.same _⟩

abbrev originalFrame := Setup.Suborder.unrestricted Paper.original
abbrev OriginalState := State originalFrame.Pos originalFrame.I

variable {e : OriginalState}

structure Preservation (h : Good originalFrame e) [Sets (originalFrame.V e)] : Prop where
  first : FirstUncountable (Stream.naturals h) (Old.successor h GroundOmega)
  graphs : ∀ z, Old.OrdinalGraph z → Old.Coded h z
  countable : ∀ z, Maps (el (Stream.naturals h)) Old.IsOrdinal z → Old.GroundStream h z
  initial : ∀ A : Type 1, has₁ e A → Size A Paper.Mu →
    Old.Initial (Old.cardinal h A) ∧ Old.cardinal h A ≈ₛ Old.carrier h A
  compare : ∀ A : Type 1, has₁ e A → Size A Paper.Mu →
    ∀ B : Type 1, has₁ e B → (Old.carrier h A ≼ Old.carrier h B ↔ Size B A)

theorem preservationEvent :
    Possible (fun e => ∀ h : Good originalFrame e, ∀ [Sets (originalFrame.V e)]
      [Base (originalFrame.V e)] [Material.Pairing (originalFrame.V e)], Preservation h) := by
  let R := originalFrame
  have threshold (A : Type 1) (t : Size A Paper.Mu) : ¬Size Paper.Reals A :=
    fun d => AboveSize.tooLarge Paper.Reals (d.under t)
  have tests := Possible.each₁ fun A : Type 1 => Possible.given fun t : Size A Paper.Mu =>
    (Old.initialPreserved R Paper.omegaOnePairs (threshold A t)).and
      (Possible.each₁ (Old.compareAbove R Paper.omegaOnePairs (threshold A t)))
  apply ((Old.omegaOne R).and ((Old.ordinalCodes R).and ((Old.ordinalStreams R).and tests))).map
  rintro e ⟨f,g,u,v⟩ h _ _ _
  exact ⟨f h,g h,u h,fun A b t => (v A b t).1 h,fun A b t B k => (v A b t).2 B k h⟩

/-- The same well-founded interpretation gives the separation
and preserves all retained ground cardinals at least μ. -/
def OriginalModel (e : OriginalState) : Prop :=
  let R := originalFrame
  ∃ (h : Good R e) (_s : Sets (R.V e)) (_p : Material.Pairing (R.V e)) (_z : Base (R.V e)),
    Family R e ∧ WellFounded (fun x y : R.V e => x ∈ y) ∧ Material.ZF (R.V e) ∧
    Material.PP (R.V e) ∧ ¬Material.FB (R.V e) ∧ Material.Cardinals.Basis (h.sort false) (h.sort true) ∧
    Preservation h

theorem originalEvent : Possible OriginalModel := by
  let R := originalFrame
  apply (R.good.and (R.zf.and (R.family.and (R.sumFailure.and (R.cardinalBasis.and
    preservationEvent))))).map
  rintro e ⟨h,⟨z,⟨p⟩,⟨s⟩⟩,f,a,k,g⟩
  letI := s
  letI := p
  letI : Base (R.V e) := ⟨z⟩
  exact ⟨h,s,p,inferInstance,f,R.foundation e,z,(k h f).pp,a,k h f,g h⟩

theorem paperPreservation (A B : Type 1) :
    ∃ e : OriginalState, Closure.Bound Nat (originalFrame.V e) ∧
      has₁ e Paper.Mu ∧ has₁ e GroundOmegaOne ∧ has₁ e A ∧ has₁ e B ∧ OriginalModel e := by
  obtain ⟨e,b,u,v,m,n,t⟩ := Possible.sample (Classical.choice originalFrame.initial)
    ((Possible.haveAt₁ Paper.Mu).and ((Possible.haveAt₁ GroundOmegaOne).and
      ((Possible.haveAt₁ A).and ((Possible.haveAt₁ B).and originalEvent))))
  have w := t
  obtain ⟨h,_⟩ := w
  exact ⟨e,countable h b,u,v,m,n,t⟩

/-- Proposition 16.2. Both ordinals in the formula are the ground
initial ordinals, including at a singular exponent. -/
def GroundPowers (h : Good originalFrame e) [Sets (originalFrame.V e)]
    [Base (originalFrame.V e)] (L : Type 1) :=
  let a := Old.cardinal h L
  let t := Old.cardinal h (L → Prop)
  Old.Initial a ∧ Old.Initial t ∧
    Width (Sets.power a) t ∧ functions a (h.sort true) ≈ₛ Sets.power a ∧
    functions a (h.sort false) ≈ₛ Sets.power a ∧
    Sets.power a ≈ₛ t ⊗ h.sort false

section
variable [GroundCH]

local instance : PowerBound Paper.Mu :=
  ⟨AboveSize.fits (fun d => noPower _ (GroundCH.reals.under d))⟩

private theorem initialFromOne (L : Type 1) (b : Size L GroundOmegaOne) :
    Possible (fun e => ∀ h : Good originalFrame e, ∀ [Sets (originalFrame.V e)]
      [Base (originalFrame.V e)], Old.Initial (Old.cardinal h L) ∧
        Old.cardinal h L ≈ₛ Old.carrier h L) := by
  let R := originalFrame
  apply Old.initialOfComparisons
  intro B small
  by_cases n : Size Paper.Reals L
  · have v : Size GroundOmega B := Classical.byContradiction fun w =>
      small ((AboveSize.fits w).under (GroundCH.reals.under n))
    apply ((Old.uncountable R).and ((Old.le R b).and (Old.le R v))).map
    rintro e ⟨z,i,j⟩ h _ _ t
    exact z h ((i h).trans (t.trans (j h)))
  exact (Old.preserves R Paper.omegaOnePairs small n).map fun _ t h _ _ => t h

theorem groundPowerEvent :
    Possible (fun e => ∀ h : Good originalFrame e, Family originalFrame e →
      ∀ [Sets (originalFrame.V e)] [Base (originalFrame.V e)] [Material.Pairing (originalFrame.V e)],
      ∀ L : Type 1, has₁ e L → Size L GroundOmegaOne → GroundPowers h L) := by
  let R := originalFrame
  have tests := Possible.each₁ fun L : Type 1 => Possible.given fun b : Size L GroundOmegaOne =>
    (initialFromOne L b).and
      ((initialFromOne (L → Prop) ((Paper.powerMono b).under (compareSize (noPower _)))).and
      (Old.longPower R (Pairing.infinite (b.under (Paper.omegaInOne.under omegaPairing.numbers))) b))
  apply (R.cardinalBasis.and tests).map
  rintro e ⟨k,w⟩ h f _ _ _ L u b
  obtain ⟨i,j,p⟩ := w L u b
  obtain ⟨a,g⟩ := i h
  obtain ⟨t,m⟩ := j h
  obtain ⟨v,y,z,d⟩ := p h f (k h f)
  have power : Sets.power (Old.cardinal h L) ≈ₛ Sets.power (Old.carrier h L) :=
    ⟨powerLe g.fwd,powerLe g.bwd⟩
  exact ⟨a,t,(v.move power.symm).replace m.symm,
    (g.functions (.refl _)).trans (y.trans power.symm),
    (g.functions (.refl _)).trans (z.trans power.symm),
    power.trans (d.trans (m.symm.prod (.refl _)))⟩

theorem paperGroundPowers (L : Type 1) :
    ∃ e : OriginalState, Closure.Bound Nat (originalFrame.V e) ∧ has₁ e L ∧
      has₁ e GroundOmegaOne ∧ OriginalModel e ∧
      ∀ h : Good originalFrame e, Family originalFrame e →
        ∀ [Sets (originalFrame.V e)] [Base (originalFrame.V e)] [Material.Pairing (originalFrame.V e)],
        ∀ A : Type 1, has₁ e A → Size A GroundOmegaOne → GroundPowers h A := by
  obtain ⟨e,b,u,v,t,p⟩ := Possible.sample (Classical.choice originalFrame.initial)
    ((Possible.haveAt₁ L).and ((Possible.haveAt₁ GroundOmegaOne).and
      (originalEvent.and groundPowerEvent)))
  have w := t
  obtain ⟨h,_⟩ := w
  exact ⟨e,countable h b,u,v,t,p⟩
end

#print axioms paperPreservation
#print axioms paperGroundPowers

end
end ChoiceProofs
