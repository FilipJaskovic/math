import FJ.SetTheory.PartitionPrinciple.Models.SymmetricNames.NameWorld
import FJ.SetTheory.PartitionPrinciple.Models.Interpretation.ArchiveReading

/-! The stock and its interpretation have exactly the same
objects up to matching of value trees. Membership ranges over
the entire stock, even in the extensionality argument. -/
namespace SymmetricTree
open Tree Name
noncomputable section
variable {C : Type 1}
namespace Shelf
variable {S : Shelf C} {on : C → Prop}

open Material (Read)

theorem member {x y : Name C} (h : S.old x) (k : S.old y) :
    obj on h ∈ obj on k ↔ Member (val on x) (val on y) := Iff.rfl

theorem read (on : C → Prop) {x : Name C} (h : S.old x) :
    Read (val on x) (obj on h) := by
  induction x with
  | node ι s x ih =>
    constructor
    · rintro ⟨i,t⟩
      exact ⟨obj on (S.below h i),(member _ _).mpr ⟨⟨i,t⟩,Eqv.refl _⟩,ih i _⟩
    intro z
    induction z using byName with | m y k =>
    intro e
    obtain ⟨i,g⟩ := (member _ _).mp e
    have id : obj on k = obj on (S.below h i.val) := (same _ _).mpr g
    exact ⟨i,id.symm ▸ ih i.val (S.below h i.val)⟩

theorem ext {a b : S.World on} (h : ∀ z, z ∈ a ↔ z ∈ b) : a = b := by
  induction a using byName with | m x u =>
  induction b using byName with | m y v =>
  cases x with | node ι s x =>
  cases y with | node α t y =>
  apply (same _ _).mpr
  apply matching.mpr
  constructor
  · intro i
    have k := S.below u i.val
    have m := (h (obj on k)).mp ((member _ _).mpr ⟨i,Eqv.refl _⟩)
    obtain ⟨j,w⟩ := (member _ _).mp m
    exact ⟨j,rfl,w⟩
  intro j
  have k := S.below v j.val
  have m := (h (obj on k)).mpr ((member _ _).mpr ⟨j,Eqv.refl _⟩)
  obtain ⟨i,w⟩ := (member _ _).mp m
  exact ⟨i,rfl,w.symm⟩

open DiagramForcing LocalClasses DiagramStage.Construction.Setup LiftedProbe
open Material.Evidence

theorem realize {D N κ : Type 1} [Order D] (F : labels N → κ → Bool) (d : Cone D)
    (T : Shelf (Node D (labels N) κ)) :
    Realization F d T.old (T.World (ProductName.on F d)) where
  sound _ h := ⟨_,read _ h⟩
  full z := by
    induction z using byName with | m x u =>
    exact ⟨x,u,read _ u⟩

end Shelf
end
end SymmetricTree

open SymmetricTree.Shelf
#print axioms realize
#print axioms ext
