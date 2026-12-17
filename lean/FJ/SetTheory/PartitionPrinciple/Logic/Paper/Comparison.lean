import FJ.SetTheory.PartitionPrinciple.Logic.Paper.Profiles

/-! Theorem B as a formula with B and H free. We quantify over representatives
of the widths. All comparisons are by injections belonging to the model. -/

namespace ChoiceProofs.Logic.Paper
open SymmetricTree.Shelf (push)
open Material (Language Pairing Sets)
open Material.Language Material.Sets
open Formula
variable {V : Type 2} [Language V] {n : Nat} {v : Fin n → V}

open Material.Cardinals
variable [Sets V] [Pairing V]

def normalForms (B H : Fin n) : Formula n :=
  .all (.ex (.ex (.ex (profile (up4 B) (up4 H) v3 v2 v1 v0))))

def compareTwo (X a b c Y d e f : Fin n) : Formula n :=
  .and ((smaller X Y).iff (.and (smaller a d) (.and (smaller b e) (smaller c f))))
    ((paired X Y).iff (.and (sameSize a d) (sameSize b e)))

def compareFrom (B H X a b c : Fin n) : Formula n :=
  .all (.all (.all (.all
    ((profile (up4 B) (up4 H) v3 v2 v1 v0).imp
      (compareTwo (up4 X) (up4 a) (up4 b) (up4 c) v3 v2 v1 v0)))))

def classification (B H : Fin n) : Formula n :=
  .and (normalForms B H) (.all (.all (.all (.all
    ((profile (up4 B) (up4 H) v3 v2 v1 v0).imp
      (compareFrom (up4 B) (up4 H) v3 v2 v1 v0))))))

theorem sat_compareTwo (X a b c Y d e f : Fin n) :
    Sat (compareTwo X a b c Y d e f) v ↔
      (v X ≼ v Y ↔ v a ≼ v d ∧ v b ≼ v e ∧ v c ≼ v f) ∧
      (Paired (v X) (v Y) ↔ v a ≈ₛ v d ∧ v b ≈ₛ v e) := by
  simp only [compareTwo,sat_and,sat_iff,sat_smaller,sat_same,sat_paired]

variable [Base V]

theorem sat_normalForms (B H : Fin n) : Sat (normalForms B H) v ↔
    ∀ X, ∃ a b c, Profile (v B) (v H) X a b c := by
  simp only [normalForms,sat_all,sat_ex,sat_profile,v3,v2,v1,v0,up4,zeroAt,entryAt]

theorem sat_compareFrom (B H X a b c : Fin n) :
    Sat (compareFrom B H X a b c) v ↔
      ∀ Y d e f, Profile (v B) (v H) Y d e f →
        (v X ≼ Y ↔ v a ≼ d ∧ v b ≼ e ∧ v c ≼ f) ∧
        (Paired (v X) Y ↔ v a ≈ₛ d ∧ v b ≈ₛ e) := by
  simp only [compareFrom,sat_all,sat_imp,sat_profile,sat_compareTwo,v3,v2,v1,v0,
    up4,zeroAt,entryAt]

theorem sat_classification (B H : Fin n) : Sat (classification B H) v ↔
    (∀ X, ∃ a b c, Profile (v B) (v H) X a b c) ∧
    ∀ X a b c, Profile (v B) (v H) X a b c →
      ∀ Y d e f, Profile (v B) (v H) Y d e f →
        (X ≼ Y ↔ a ≼ d ∧ b ≼ e ∧ c ≼ f) ∧
        (Paired X Y ↔ a ≈ₛ d ∧ b ≈ₛ e) := by
  simp only [classification,sat_and,sat_normalForms,sat_all,sat_imp,sat_profile,
    sat_compareFrom,v3,v2,v1,v0,up4,zeroAt,entryAt]

theorem comparison {B H : Fin n} {W : V} (p : Classification (v B) (v H) W) :
    Sat (classification B H) v :=
  (sat_classification ..).mpr ⟨p.normalForm,
    fun _ _ _ _ x _ _ _ _ y => ⟨p.compare x y,p.paired x y⟩⟩

end ChoiceProofs.Logic.Paper
