import FJ.SetTheory.PartitionPrinciple.Logic.Paper.Families
import FJ.SetTheory.PartitionPrinciple.Cardinals.RowChoice

/-! Choice and simultaneous wellordering with no restriction on the index set.
Only the members of the family must admit wellorders. -/

namespace ChoiceProofs.Logic.Paper
open SymmetricTree.Shelf (push)
open Material (Language Pairing Sets)
open Material.Language Material.Sets
open Formula
variable {V : Type 2} [Language V] {n : Nat} {v : Fin n → V}

open Material.Cardinals
variable [Sets V] [Pairing V]

def orderedRows (f : Fin n) : Formula n :=
  .all (.all ((entry (up2 f) v1 v0).imp (wellord v0)))

def nonemptyRows (f : Fin n) : Formula n :=
  .all (.all ((entry (up2 f) v1 v0).imp (inhabited v0)))

def chooses (f c : Fin n) : Formula n :=
  .all (.all (.all ((entry (up3 f) v2 v1).imp
    ((entry (up3 c) v2 v0).imp (mem v0 v1)))))

def orders (f r : Fin n) : Formula n :=
  .all (.all (.all ((entry (up3 f) v2 v1).imp
    ((entry (up3 r) v2 v0).imp (.and (orderedBy v1 v0)
      (.ex ((cartesian v0 v2 v2).and (subset v1 v0))))))))

def choiceOnRows : Sentence :=
  .all (.all ((family v1 v0).imp ((orderedRows v0).imp
    (.and (.ex (.and (family v2 v0) (orders v1 v0)))
      ((nonemptyRows v0).imp (.ex (.and (family v2 v0) (chooses v1 v0))))))))

def equalOnRows : Sentence :=
  .all (.all (.all (.all (.all
    ((family v4 v3).imp ((family v4 v2).imp ((orderedRows v3).imp
      ((allEqual v3 v2).imp ((taggedSum v4 v3 v1).imp
        ((taggedSum v4 v2 v0).imp (sameSize v1 v0)))))))))))

theorem sat_orderedRows (f : Fin n) : Sat (orderedRows f) v ↔
    ∀ i x, Material.edge (v f) i x → WO x := by
  simp only [orderedRows,sat_all,sat_imp,sat_entry,sat_wellord,up2,v1,v0,entryAt,zeroAt]

theorem sat_nonemptyRows (f : Fin n) : Sat (nonemptyRows f) v ↔
    ∀ i x, Material.edge (v f) i x → Inh x := by
  simp only [nonemptyRows,sat_all,sat_imp,sat_entry,sat_inhabited,Inh,up2,v1,v0,entryAt,zeroAt]

theorem sat_chooses (f c : Fin n) : Sat (chooses f c) v ↔
    ∀ i x y, Material.edge (v f) i x → Material.edge (v c) i y → y ∈ x := by
  simp only [chooses,sat_all,sat_imp,sat_entry,sat_mem,up3,v2,v1,v0,entryAt,zeroAt]

theorem sat_orders (f r : Fin n) : Sat (orders f r) v ↔
    ∀ i x y, Material.edge (v f) i x → Material.edge (v r) i y →
      Material.OrderOn x y ∧ Material.sub y (x ⊗ x) := by
  simp only [orders,sat_all,sat_imp,sat_entry,sat_and,sat_orderedBy,sat_ex,
    sat_cartesian,sat_subset,up3,v2,v1,v0,entryAt,zeroAt,exists_eq_left]

variable [Base V]

theorem sat_choiceOnRows (m : MemberChoice V) (w : Fin 0 → V) : Sat choiceOnRows w := by
  simp only [choiceOnRows,sat_all,sat_imp,sat_family,sat_orderedRows,sat_and,sat_ex,
    sat_orders,sat_nonemptyRows,sat_chooses,v2,v1,v0,entryAt,zeroAt]
  intro I f h o
  have eq (i : V) (t : i ∈ I) := (readGraph h i _).mpr ⟨t,rfl⟩
  constructor
  · obtain ⟨r,k,s⟩ := m.orders I f h (fun i t => o _ _ (eq i t))
    refine ⟨r,k,?_⟩
    intro i x y a b
    obtain ⟨u,rfl⟩ := (readGraph h ..).mp a
    cases ((readGraph k ..).mp b).2
    exact (s i u).symm
  intro b
  obtain ⟨c,k,s⟩ := m.choose I f h (fun i t => ⟨o _ _ (eq i t),b _ _ (eq i t)⟩)
  refine ⟨c,k,?_⟩
  intro i x y a r
  obtain ⟨u,rfl⟩ := (readGraph h ..).mp a
  cases ((readGraph k ..).mp r).2
  exact s i u

theorem sat_equalOnRows (m : MemberChoice V) (w : Fin 0 → V) : Sat equalOnRows w := by
  simp only [equalOnRows,sat_all,sat_imp,sat_family,sat_orderedRows,sat_allEqual,
    sat_sum,sat_sameSize,v4,v3,v2,v1,v0,entryAt,zeroAt]
  intro I f g X Y h k o b
  exact m.sum I f g X Y h k (fun _ _ _ p q => ⟨o _ _ p,b _ _ _ p q⟩)

end ChoiceProofs.Logic.Paper
