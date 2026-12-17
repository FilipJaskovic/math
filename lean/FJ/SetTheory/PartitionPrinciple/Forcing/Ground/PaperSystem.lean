import FJ.SetTheory.PartitionPrinciple.Forcing.Ground.Continuum
import FJ.SetTheory.PartitionPrinciple.Forcing.Ground.PowerRestriction
import FJ.SetTheory.PartitionPrinciple.Forcing.Ground.PresetOrdinals

/-! The two-sorted construction at the cardinals of §§3–4. The choice of
diagrams and the local comparison requests precede both generic filters.
The invariant name bounds in §16 are also proved before interpretation. -/
namespace DiagramStage.Construction.Paper
open DiagramForcing DiagramSelection LocalClasses CountableGround
open Setup Setup.Families SymmetricTree
noncomputable section

def diagrams (C : Type 1) [Capacity C] : Setup (AboveSize C) (AboveSize (AboveSize C)) :=
  setup (AboveSize.calendar (Pairing.ofCapacity C))
    (AboveSize.increase (Pairing.ofCapacity _))

abbrev original := diagrams Reals
abbrev selected [GroundCH] := diagrams GroundOmegaOne

theorem constructed : Nonempty (Complete Mu) := ⟨original.D⟩

variable {M N : Type 1} [Index M] [Capacity M] [FitsRows M GroundOmegaOne]
variable (S : Setup M N) (k : Size M GroundOmegaOne)

def prepared (S : Setup M N) (k : Size M GroundOmegaOne) :=
  let κ := GroundOmegaOne
  (library S κ).Adequate (grid S κ).basis (grid S κ).mark ∧
  Grid.Fixed (grid S κ) (checks S κ) (library S κ)
    standard (ParentGraph.roster S) (appearances S) ∧
  Grid.separates (grid S κ) (questions S κ) ∧
  (programme S κ standard k).Written (questions S κ)

theorem before : prepared S k :=
  ⟨supportsModel _ _,Setup.Families.original _ _ _,differs _ _ omegaOneLarge,Grid.Program.written _⟩

/-- Each individual follow-up computation uses only the tests listed
for that job. No genericity for the whole ground is a premise here. -/
theorem localAnswers (F : labels N → GroundOmegaOne → Bool) :
    let s := programme S GroundOmegaOne standard k
    (∀ x y h m p b, (s.pairs x y h m p b).answers (appearances S) F) ∧
    (∀ j h p b, (s.fibres j h p b).answers F) := by
  constructor
  · intro x y h m p b
    exact pairFields standard
      (Classical.choice (PreparedInput.existsAt (Atomic.has_support standard x y h m) k b p))
      (orders _) (orders _) omegaOneLarge F
  intro j h p b
  exact parentFields standard (Classical.choice (S.prepareParent h k b p))
    (orders _) omegaOneLarge F

instance allowsCountable (M : Type 1) : FitsRows M GroundOmegaOne :=
  ⟨fun _ => omegaOneSmall⟩

theorem atContinuum : prepared original kappaBound := before _ _

theorem atAlephTwo [GroundCH] : prepared selected oneInTwo := before _ _

theorem powerMono {L X : Type 1} (h : Size L X) : Size (L → Prop) (X → Prop) := by
  obtain ⟨f,i⟩ := h
  let lift (s : X → Prop) (t : L) := ∃ x, f x = t ∧ s x
  have recover (s : X → Prop) (x : X) : lift s (f x) ↔ s x :=
    ⟨fun ⟨_,e,p⟩ => i e ▸ p,fun p => ⟨_,rfl,p⟩⟩
  exact ⟨lift,fun s t e => funext fun x => propext (by rw [← recover s x,← recover t x,e])⟩

variable [GroundCH] {L X : Type 1}
theorem conditions (p : selected.conditions) :
    Size GroundOmegaTwo (Option (Bits (Subtype (selected.ground.has p)) GroundOmegaOne)) :=
  ((selected.site p).bits oneInTwo).option

theorem nameBound (r : Pairing L) (b : Size L GroundOmegaOne)
    (a : Marked selected.ground GroundOmegaOne)
    (f : X → L → Value (Marked selected.ground GroundOmegaOne))
    (s : ∀ x i, Ground.Invariant a.dia (f x i))
    (d : ∀ x y, Equates a (f x) (f y) → x = y) : Size (L → Prop) X :=
  Ground.nameBound r (Size.same GroundOmegaOne) b
    ((powerMono b).under (twoInPower.under (conditions a.dia))) a LiftedProbe.Order.rfl f s d

theorem atOne (h : GroundCH.next)
    (a : Marked selected.ground GroundOmegaOne)
    (f : X → GroundOmegaOne → Value (Marked selected.ground GroundOmegaOne))
    (s : ∀ x i, Ground.Invariant a.dia (f x i))
    (d : ∀ x y, Equates a (f x) (f y) → x = y) : Size GroundOmegaTwo X :=
  h.under (nameBound (Pairing.ofCapacity _) (Size.same _) a f s d)

end
end DiagramStage.Construction.Paper

open DiagramStage.Construction.Paper
#print axioms atContinuum
#print axioms atAlephTwo
#print axioms localAnswers
#print axioms nameBound
#print axioms atOne
