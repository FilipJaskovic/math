import FJ.SetTheory.PartitionPrinciple.Logic.Strict
import FJ.SetTheory.PartitionPrinciple.Models.ProductFormula

/-! The constant-summand formulation of the two nonimplications. -/
namespace ChoiceProofs.Logic
open Formula
variable {E : Relation} {n : Nat} {v : Fin n → Nat}

def rectangle (I A P : Fin n) : Formula n :=
  .all ((mem v0 P.succ).iff (.ex (.ex ((mem v1 (up3 I)).and
    ((mem v0 (up3 A)).and (kuratowski v2 v1 v0))))))

theorem holds_rectangle (I A P : Fin n) :
    holds E (rectangle I A P) v ↔
    ∀ z, E z (v P) ↔ ∃ i x, E i (v I) ∧ E x (v A) ∧ ordered E z i x := by
  simp only [holds, holds_all, holds_iff, first, extended, v0, v1, v2, up3,
    rectangle, holds_kuratowski]

def constantSize (I f A : Fin n) : Formula n :=
  .all (.all ((mem v1 (up2 I)).imp ((entry (up2 f) v1 v0).imp (sameSize v0 (up2 A)))))

theorem holds_constantSize (I f A : Fin n) :
    holds E (constantSize I f A) v ↔
    ∀ i U, E i (v I) → edge E (v f) i U → equinumerous E U (v A) := by
  simp only [holds, holds_all, holds_imp, first, extended, v0, v1, up2,
    constantSize, holds_entry, holds_sameSize]

def products : Sentence :=
  .all (.all (.all (.all (.all ((family v4 v3).imp ((constantSize v4 v3 v2).imp
    ((taggedSum v4 v3 v1).imp ((rectangle v4 v2 v0).imp (sameSize v1 v0)))))))))

theorem product_truth : trueIn E products ↔ ProductFormula E := by
  simp only [holds, holds_all, holds_imp, first, extended, v0, v1, v2, v3, v4,
    trueIn, products, family, holds_functionGraph, holds_constantSize, holds_taggedSum,
    holds_rectangle, holds_sameSize, ProductFormula]

def withProducts (s : Sentence) := Axiom s ∨ s = products

theorem noProductsFromPP : ¬Proves withPP products := by
  obtain ⟨E,_,z,u,_,_,h⟩ := ChoiceProofs.productFailure
  have m : models E withPP := by
    rintro s (a|rfl)
    · exact zf_truth.mpr z s a
    exact pp_truth.mpr u
  exact fun d => h (product_truth.mp (sentenceSound m d))

theorem noChoiceFromProducts : ¬Proves withProducts choice := by
  obtain ⟨E,_,z,_,u,h⟩ := ChoiceProofs.productsWithoutChoice
  have m : models E withProducts := by
    rintro s (a|rfl)
    · exact zf_truth.mpr z s a
    exact product_truth.mpr u
  exact fun d => h (choice_truth.mp (sentenceSound m d))

end ChoiceProofs.Logic

#print axioms ChoiceProofs.Logic.noProductsFromPP
#print axioms ChoiceProofs.Logic.noChoiceFromProducts
