import FJ.SetTheory.PartitionPrinciple.Logic.Paper.Comparison

/-! An internal list of prescribed families, increasing along the given wellorder. -/

namespace ChoiceProofs.Logic.Paper
open SymmetricTree.Shelf (push)
open Material (Language Pairing Sets)
open Material.Language Material.Sets
open Formula
variable {V : Type 2} [Language V] {n : Nat} {v : Fin n → V}

open Material.Cardinals
variable [Sets V] [Pairing V]

def sameTerms (g J H : Fin n) : Formula n :=
  .all (.all ((entry (up2 g) v1 v0).imp
    (.and (family (up2 J) v0) (rowsOfSize v0 (up2 H)))))

def increasing (g J l : Fin n) : Formula n :=
  .all (.all (.all (.all (.all (.all
    ((entry (up6 g) v5 v3).imp ((entry (up6 g) v4 v2).imp
      ((entry (up6 l) v5 v4).neg.imp ((taggedSum (up6 J) v2 v1).imp
        ((taggedSum (up6 J) v3 v0).imp
          (.and (smaller v1 v0) (.neg (smaller v0 v1)))))))))))))

def chains (H : Fin n) : Formula n :=
  .all (.all ((orderedBy v1 v0).imp
    (.ex (.ex (.and (family v3 v0)
      (.and (sameTerms v0 v1 (up4 H)) (increasing v0 v1 v2)))))))

theorem sat_sameTerms (g J H : Fin n) : Sat (sameTerms g J H) v ↔
    ∀ i f, Material.edge (v g) i f →
      Material.indexed (v J) f ∧ ∀ j t, Material.edge f j t → Material.bijects t (v H) := by
  simp only [sameTerms,sat_all,sat_imp,sat_and,sat_entry,sat_family,sat_rowsOfSize,
    up2,v1,v0,zeroAt,entryAt]

theorem sat_increasing (g J l : Fin n) : Sat (increasing g J l) v ↔
    ∀ i j f r X Y, Material.edge (v g) i f → Material.edge (v g) j r →
      ¬Material.edge (v l) i j → Material.sumOf (v J) r X → Material.sumOf (v J) f Y →
      X ≼ Y ∧ ¬Y ≼ X := by
  simp only [increasing,sat_all,sat_imp,sat_entry,sat_neg,sat_sum,sat_and,sat_smaller,
    up6,up5,up4,v5,v4,v3,v2,v1,v0,zeroAt,entryAt]

variable [Base V]

theorem sat_chains {H : Fin n} {B W : V} (p : Classification B (v H) W) : Sat (chains H) v := by
  simp only [chains,sat_all,sat_imp,sat_orderedBy,sat_ex,sat_and,sat_family,sat_sameTerms,
    sat_increasing,v3,v2,v1,v0,up4,zeroAt,entryAt]
  intro I l o
  obtain ⟨J,g,k,d,c⟩ := p.chains I l o
  refine ⟨J,g,k,?_,?_⟩
  · intro i f h
    obtain ⟨m,rfl⟩ := (readGraph k ..).mp h
    refine ⟨(d i m).1,?_⟩
    intro j t a
    obtain ⟨u,rfl⟩ := (readGraph (d i m).1 ..).mp a
    exact (d i m).2 _ u
  intro i j f r X Y h u b
  obtain ⟨s,rfl⟩ := (readGraph k ..).mp h
  obtain ⟨t,rfl⟩ := (readGraph k ..).mp u
  exact c i j X Y s (mem_seg.mpr ⟨t,b⟩)

end ChoiceProofs.Logic.Paper
