import FJ.SetTheory.PartitionPrinciple.Logic.Paper.Families
import FJ.SetTheory.PartitionPrinciple.Cardinals.Classification

/-! The three cardinal coordinates. Each coordinate is specified by a maximum
over internal wellorderable sets, independently of any chosen order type. -/

namespace ChoiceProofs.Logic.Paper
open SymmetricTree.Shelf (push)
open Material (Language Pairing Sets)
open Material.Language Material.Sets
open Formula
variable {V : Type 2} [Language V] {n : Nat} {v : Fin n → V}

open Material.Cardinals
variable [Sets V] [Pairing V]

def width (x a : Fin n) : Formula n :=
  .and (wellord a) (.and (smaller a x)
    (.all ((wellord v0).imp ((smaller v0 x.succ).imp (smaller v0 a.succ)))))

theorem sat_width (x a : Fin n) : Sat (width x a) v ↔ Width (v x) (v a) := by
  simp only [width,sat_and,sat_all,sat_wellord,sat_smaller,sat_imp,v0,zeroAt,entryAt]
  exact ⟨fun h => ⟨h.1,h.2.1,fun {_} => h.2.2 _⟩,fun h => ⟨h.wo,h.le,fun _ => h.bound⟩⟩

def copies (x b a : Fin n) : Formula n :=
  .and (wellord a) (.and (copiesIn a b x)
    (.all ((wellord v0).imp ((copiesIn v0 b.succ x.succ).imp (smaller v0 a.succ)))))

theorem sat_copies (x b a : Fin n) : Sat (copies x b a) v ↔ Copies (v x) (v b) (v a) := by
  simp only [copies,sat_and,sat_all,sat_wellord,sat_smaller,sat_imp,sat_copiesIn,v0,zeroAt,entryAt]
  exact ⟨fun h => ⟨h.1,h.2.1,fun {_} => h.2.2 _⟩,fun h => ⟨h.wo,h.le,fun _ => h.bound⟩⟩

def coordinates (B H X a b c : Fin n) : Formula n :=
  .and (width X a) (.and (copies X H b) (copies X B c))

theorem sat_coordinates (B H X a b c : Fin n) : Sat (coordinates B H X a b c) v ↔
    Width (v X) (v a) ∧ Copies (v X) (v H) (v b) ∧ Copies (v X) (v B) (v c) := by
  simp only [coordinates,sat_and,sat_width,sat_copies]

def appendCopies (z a k b : Fin n) : Formula n :=
  .ex ((cartesian v0 k.succ b.succ).and (disjoint z.succ a.succ v0))

variable [Base V]

theorem sat_append (z a k b : Fin n) :
    Sat (appendCopies z a k b) v ↔ v z = v a ⊕ₛ v k ⊗ v b := by
  simp only [appendCopies,sat_ex,sat_and,sat_cartesian,sat_disjoint,v0,zeroAt,entryAt,exists_eq_left]

def decomposition (B H X a b c : Fin n) : Formula n :=
  .ex (.and (cartesian v0 b.succ H.succ)
    (.ex (.and (appendCopies v0 v1 (up2 c) (up2 B))
      (.ex (.and (disjoint v0 (up3 a) v1) (sameSize (up3 X) v0))))))

theorem sat_decomposition (B H X a b c : Fin n) :
    Sat (decomposition B H X a b c) v ↔ v X ≈ₛ normal (v H) (v B) (v a) (v b) (v c) := by
  simp only [decomposition,sat_ex,sat_and,sat_cartesian,sat_append,sat_disjoint,sat_same,
    v1,v0,up3,up2,zeroAt,entryAt,exists_eq_left,normal]

def profile (B H X a b c : Fin n) : Formula n :=
  (coordinates B H X a b c).and (decomposition B H X a b c)

theorem sat_profile (B H X a b c : Fin n) :
    Sat (profile B H X a b c) v ↔ Profile (v B) (v H) (v X) (v a) (v b) (v c) := by
  simp only [profile,sat_and,sat_coordinates,sat_decomposition]
  exact ⟨fun ⟨⟨w,h,t⟩,f⟩ => ⟨w,h,t,f⟩,fun p => ⟨⟨p.width,p.mid,p.top⟩,p.nf⟩⟩

end ChoiceProofs.Logic.Paper
