import FJ.SetTheory.PartitionPrinciple.Models.Interpretation.WorldUnion

/-! For an interpretation of actual well-founded name trees,
membership descends to a direct child of any chosen representative.
This argument only applies where induction on the names is available. -/
namespace Material
open Language
universe u
variable {V : Type u} [Language V]

def Foundation (V : Type u) [Language V] :=
  ∀ x : V, (∃ z, z ∈ x) → ∃ z, z ∈ x ∧ ∀ w, w ∈ z → w ∉ x
end Material
namespace SymmetricTree
open Tree Name
noncomputable section
variable {C : Type 1}
namespace Shelf
variable {S : Shelf C} {on : C → Prop}

theorem inductionOn {f : S.World on → Prop} (a : S.World on)
    (h : ∀ y, (∀ z, z ∈ y → f z) → f y) : f a := by
  induction a using byName with | m v k =>
  induction v with | node ι s x ih =>
  apply h
  intro z l
  obtain ⟨i,_,rfl⟩ := (entry k).mp l
  exact ih i _

theorem regular (S : Shelf C) (on : C → Prop) : Material.Foundation (S.World on) := by
  rintro x ⟨y,k⟩
  induction y using inductionOn with | h z ih =>
  by_cases m : ∃ w, w ∈ z ∧ w ∈ x
  · obtain ⟨w,b,u⟩ := m
    exact ih _ b u
  exact ⟨z,k,fun w e f => m ⟨w,e,f⟩⟩

end Shelf
end
end SymmetricTree

#print axioms SymmetricTree.Shelf.regular
