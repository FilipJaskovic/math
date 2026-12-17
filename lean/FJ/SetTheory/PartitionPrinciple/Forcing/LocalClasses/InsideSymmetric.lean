import FJ.SetTheory.PartitionPrinciple.Forcing.LocalClasses.InternalCover
import FJ.SetTheory.PartitionPrinciple.Models.SymmetricNames.NamedSelection

/-! Use the three kinds of interpreted evidence in the model of
ZF. Only wellorders of specified ground index sets occur. No function
selecting representatives or names of members of the universe occurs. -/

namespace Assemble.Reduction
open DiagramForcing DiagramSelection SymmetricTree Tree
open DiagramStage.Construction.Setup
variable {Z Y B E L κ : Type 1}

def candidates {A : Type 1} (b : B → A) (E : Type 1) :=
  ∀ x : E → B → Prop, (∀ e, ∃ i, x e i) →
    ∃ (U : Type 1) (_ : WellOrdered U) (a : U → A),
      ∀ e, ∃ i y, a i = b y ∧ x e y

theorem located {A : Type 1} {b : B → A} (hi : Function.Injective b)
    (m : candidates b E) : Located E B := by
  intro x k
  obtain ⟨U,o,a,v⟩ := m x k
  exact ⟨U,o,fun i y => a i = b y,fun h g => hi (h.symm.trans g),v⟩

theorem inside [WellOrdered E] [WellOrdered L]
    {A : Type 1} (b : B → A) (hi : Function.Injective b)
    (first : Nonempty (PartialCover E B Z))
    (second : Nonempty (PartialCover L B (Y → Z → Prop)))
    (localComparisons : evidence b) (pools : candidates b E)
    (f : Z → Y) (onto : ∀ y, ∃ z, f z = y) :
    ∃ j, Injects (fun _ : Y => True) (fun _ : Z => True) j := by
  obtain ⟨t⟩ := first
  obtain ⟨r⟩ := second
  exact t.unrestricted f r (classes b hi localComparisons) (located hi pools) onto

end Assemble.Reduction
#print axioms Assemble.Reduction.inside
