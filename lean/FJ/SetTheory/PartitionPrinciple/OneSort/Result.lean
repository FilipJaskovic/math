import FJ.SetTheory.PartitionPrinciple.OneSort.Bridge
import FJ.SetTheory.PartitionPrinciple.Models.SelectedModelTheorem

/-! The model for Corollary 2.3 has a set admitting no selector on its
nonempty subsets. Both the selector and any bijection of sums are internal. -/
namespace ChoiceProofs
open DiagramStage.Construction CountableGround Event
open Material.Cardinals

def Selector {V : Type 2} [Material.Language V] [Material.Sets V] (S r : V) :=
  Material.single r ∧ ∀ Y, Material.sub Y S → Inh Y →
    ∃ y, y ∈ Y ∧ Material.edge r Y y

def HomogeneousModel (V : Type 2) [Material.Language V] : Prop :=
  ∃ (_s : Material.Sets V) (_z : Base V),
      Nonempty (Material.Pairing V) ∧ Closure.Bound Nat V ∧
      WellFounded (fun x y : V => x ∈ y) ∧ Material.ZF V ∧
      Material.PP V ∧ Material.ChoiceWO V ∧ Material.FB V ∧
      ∃ S : V, ¬WO S ∧ Homogeneous S ∧ ¬∃ r, Selector S r

attribute [local instance] ArraySize.wide

noncomputable abbrev plainFrame :=
  Setup.Suborder.frame (Plain.setupPlain ArraySize.calendar
    (AboveSize.increase (Pairing.ofCapacity ArraySize.K)) :
      Setup ArraySize.K (AboveSize ArraySize.K) Plain.OneSort)

theorem plainEvent :
    Possible (fun e : State plainFrame.Pos plainFrame.I =>
      Closure.Bound Nat (Subtype e.act) → HomogeneousModel (plainFrame.V e)) := by
  let R := plainFrame
  apply Possible.map
    (R.good.and (R.zf.and (R.located.and ((Plain.homogeneous R).and (Plain.Outside.tests R)))))
  rintro e ⟨h,⟨z,⟨p⟩,⟨s⟩⟩,f,a,d⟩ b
  letI := s
  letI := p
  letI : Base (R.V e) := ⟨z⟩
  obtain ⟨n,w⟩ := a h f
  refine ⟨s,inferInstance,⟨p⟩,Setup.Suborder.Frame.countable h b,
    R.foundation e,z,w.pp,w.seed.choiceWO,w.sums,_,n,w,?_⟩
  rintro ⟨r,t,k⟩
  obtain ⟨x,u,rfl⟩ := h.read.total r
  obtain ⟨_,g⟩ := d _ u
  exact Plain.Outside.noChoice h f.toSides g u t k

theorem sumsWithoutChoice :
    ∃ (V : Type 2) (_l : Material.Language V) (_s : Material.Sets V) (_z : Base V),
      Nonempty (Material.Pairing V) ∧ Closure.Bound Nat V ∧
      WellFounded (fun x y : V => x ∈ y) ∧ Material.ZF V ∧
      Material.PP V ∧ Material.ChoiceWO V ∧ Material.FB V ∧
      ∃ S : V, ¬WO S ∧ Homogeneous S ∧ ¬∃ r, Selector S r := by
  obtain ⟨e,b,f⟩ := Possible.sample (Classical.choice (Plain.initial plainFrame)) plainEvent
  exact ⟨plainFrame.V e,inferInstance,f b⟩

end ChoiceProofs

#print axioms ChoiceProofs.sumsWithoutChoice
