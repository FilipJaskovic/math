import FJ.SetTheory.PartitionPrinciple.Logic.Paper.Orders
import FJ.SetTheory.PartitionPrinciple.Cardinals.Paired

/-! Tagged sums and pointwise equipotence, without any choice of a row bijection. -/

namespace ChoiceProofs.Logic.Paper
open SymmetricTree.Shelf (push)
open Material (Language Pairing Sets)
open Material.Language Material.Sets
open Formula
variable {V : Type 2} [Language V] {n : Nat} {v : Fin n → V}

open Material.Cardinals
variable [Sets V] [Pairing V]

theorem sat_family (I f : Fin n) : Sat (family I f) v ↔ Material.indexed (v I) (v f) := by
  simp only [family,sat_ex,sat_graph,v0,zeroAt,entryAt,Material.indexed]

theorem sat_sum (I f X : Fin n) : Sat (taggedSum I f X) v ↔ Material.sumOf (v I) (v f) (v X) := by
  simp only [taggedSum,sat_all,sat_iff,sat_mem,sat_ex,sat_and,sat_entry,sat_pair,
    v3,v2,v1,v0,up4,zeroAt,entryAt,Material.sumOf]

def allEqual (f g : Fin n) : Formula n :=
  .all (.all (.all ((entry (up3 f) v2 v1).imp
    ((entry (up3 g) v2 v0).imp (sameSize v1 v0)))))

theorem sat_allEqual (f g : Fin n) : Sat (allEqual f g) v ↔
    ∀ i x y, Material.edge (v f) i x → Material.edge (v g) i y → Material.bijects x y := by
  simp only [allEqual,sat_all,sat_imp,sat_entry,sat_sameSize,v2,v1,v0,up3,zeroAt,entryAt]

def v5 : Fin (n+6) := v4.succ
def up5 (i : Fin n) := (up4 i).succ
def up6 (i : Fin n) := (up5 i).succ

def paired (X Y : Fin n) : Formula n :=
  .ex (.ex (.ex (.ex (.ex
    (.and (family v4 v3) (.and (family v4 v2) (.and (allEqual v3 v2)
      (.and (taggedSum v4 v3 v1) (.and (taggedSum v4 v2 v0)
        (.and (sameSize v1 (up5 X)) (sameSize v0 (up5 Y))))))))))))

theorem sat_paired (X Y : Fin n) : Sat (paired X Y) v ↔ Paired (v X) (v Y) := by
  simp only [paired,sat_ex,sat_and,sat_family,sat_allEqual,sat_sum,sat_sameSize,
    v4,v3,v2,v1,v0,up5,up4,zeroAt,entryAt,Paired]

def rowsOfSize (f H : Fin n) : Formula n :=
  .all (.all ((entry (up2 f) v1 v0).imp (sameSize v0 (up2 H))))

theorem sat_rowsOfSize (f H : Fin n) : Sat (rowsOfSize f H) v ↔
    ∀ i x, Material.edge (v f) i x → Material.bijects x (v H) := by
  simp only [rowsOfSize,sat_all,sat_imp,sat_entry,sat_sameSize,v1,v0,up2,zeroAt,entryAt]

variable [Base V] {I f g : V}

omit [Pairing V] in
theorem rows_equal (h : Material.indexed I f) (k : Material.indexed I g) :
    (∀ i x y, Material.edge f i x → Material.edge g i y → Material.bijects x y) ↔
    (∀ i, i ∈ I → ev f i ≈ₛ ev g i) := by
  constructor
  · intro t i m
    exact ofBij (t i _ _ ((readGraph h ..).mpr ⟨m,rfl⟩) ((readGraph k ..).mpr ⟨m,rfl⟩))
  intro t i x y p q
  obtain ⟨u,rfl⟩ := (readGraph h ..).mp p
  cases ((readGraph k ..).mp q).2
  exact (t i u).bij

def realizes (I f X : Fin n) : Formula n :=
  .ex (.and (family I.succ v0) (.and (allEqual v0 f.succ)
    (.ex (.and (taggedSum (up2 I) v1 v0) (sameSize v0 (up2 X))))))

theorem sat_realizes (A F X : Fin n) (h : Material.indexed (v A) (v F)) :
    Sat (realizes A F X) v ↔ Realizes (v A) (ev (v F)) (v X) := by
  simp only [realizes,sat_ex,sat_and,sat_family,sat_allEqual,sat_sum,sat_same,
    v1,v0,up2,zeroAt,entryAt,Realizes.graph]
  constructor
  · rintro ⟨p,l,k,Z,d,a⟩
    rw [sumEq l d] at a
    exact ⟨p,l,(rows_equal l h).mp k,a⟩
  rintro ⟨p,l,k,a⟩
  exact ⟨p,l,(rows_equal l h).mpr k,_,sumGraph (fnEv p) (readGraph l),a⟩

end ChoiceProofs.Logic.Paper
