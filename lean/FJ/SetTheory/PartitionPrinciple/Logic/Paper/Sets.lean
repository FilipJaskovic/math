import FJ.SetTheory.PartitionPrinciple.Logic.Paper.Graphs
import FJ.SetTheory.PartitionPrinciple.Cardinals.Powers

/-! Equations for the objects in the cardinal formulas. -/

namespace ChoiceProofs.Logic.Paper
open SymmetricTree.Shelf (push)
open Material (Language Pairing Sets)
open Material.Language Material.Sets
open Formula
variable {V : Type 2} [Language V] {n : Nat} {v : Fin n → V}

open Material.Cardinals
variable [Sets V] [Pairing V]

def cartesian (z a b : Fin n) : Formula n :=
  .all ((mem v0 z.succ).iff (.ex (.ex ((mem v1 (up3 a)).and
    ((mem v0 (up3 b)).and (kuratowski v2 v1 v0))))))

theorem sat_cartesian (z a b : Fin n) : Sat (cartesian z a b) v ↔ v z = v a ⊗ v b := by
  simp only [cartesian,sat_all,sat_iff,sat_mem,sat_ex,sat_and,sat_pair,v2,v1,v0,up3,
    zeroAt,entryAt]
  exact ⟨fun p => Sets.ext fun _ => (p _).trans prod_mem.symm,fun h _ => by rw [h,prod_mem]⟩

def powerset (z a : Fin n) : Formula n := .all ((mem v0 z.succ).iff (subset v0 a.succ))

omit [Pairing V] in
theorem sat_powerset (z a : Fin n) : Sat (powerset z a) v ↔ v z = power (v a) := by
  simp only [powerset,sat_all,sat_iff,sat_mem,sat_subset,v0,zeroAt,entryAt]
  exact ⟨fun p => Sets.ext fun _ => (p _).trans power_mem.symm,
    fun h _ => by rw [h,power_mem]⟩

def copiesIn (a b x : Fin n) : Formula n :=
  .ex ((cartesian v0 a.succ b.succ).and (smaller v0 x.succ))

theorem sat_copiesIn (a b x : Fin n) :
    Sat (copiesIn a b x) v ↔ v a ⊗ v b ≼ v x := by
  simp only [copiesIn,sat_ex,sat_and,sat_cartesian,sat_smaller,v0,zeroAt,entryAt,
    exists_eq_left]

def withinProduct (x a b : Fin n) : Formula n :=
  .ex ((cartesian v0 a.succ b.succ).and (smaller x.succ v0))

theorem sat_within (x a b : Fin n) :
    Sat (withinProduct x a b) v ↔ v x ≼ v a ⊗ v b := by
  simp only [withinProduct,sat_ex,sat_and,sat_cartesian,sat_smaller,v0,zeroAt,entryAt,
    exists_eq_left]

variable [Base V]
def space (z a b : Fin n) : Formula n :=
  .all ((mem v0 z.succ).iff (functionGraph v0 a.succ b.succ))

theorem sat_space (z a b : Fin n) : Sat (space z a b) v ↔ v z = functions (v a) (v b) := by
  simp only [space,sat_all,sat_iff,sat_mem,sat_graph,v0,zeroAt,entryAt]
  exact ⟨fun p => Sets.ext fun _ => (p _).trans mem_functions.symm,
    fun h _ => by rw [h,mem_functions]⟩

def exponent (i a b : Fin n) : Formula n :=
  .ex ((space v0 i.succ a.succ).and (sameSize v0 b.succ))

theorem sat_exponent (i a b : Fin n) :
    Sat (exponent i a b) v ↔ functions (v i) (v a) ≈ₛ v b := by
  simp only [exponent,sat_ex,sat_and,sat_space,sat_same,v0,zeroAt,entryAt,exists_eq_left]

def emptySet (a : Fin n) : Formula n := .all (.neg (mem v0 a.succ))

omit [Pairing V] in
theorem sat_empty (a : Fin n) : Sat (emptySet a) v ↔ v a = nil := by
  simp only [emptySet,sat_all,sat_neg,sat_mem,v0,zeroAt,entryAt]
  exact ⟨fun p => Sets.ext fun x => iff_of_false (p x) (not_nil x),
    fun h _ => by rw [h]; exact not_nil _⟩

def disjoint (z a b : Fin n) : Formula n :=
  .ex ((emptySet v0).and (.ex ((pairSet v0 v1 v1).and
    (.all ((mem v0 (up3 z)).iff
      ((.ex ((mem v0 (up4 a)).and (kuratowski v1 v3 v0)) : Formula _).or
       (.ex ((mem v0 (up4 b)).and (kuratowski v1 v2 v0)))))))))

theorem sat_disjoint (z a b : Fin n) : Sat (disjoint z a b) v ↔ v z = v a ⊕ₛ v b := by
  have oneEq : Pairing.two (nil : V) nil = one :=
    Sets.ext fun _ => Pairing.mem.trans mem_two.symm
  simp only [disjoint,sat_ex,sat_and,sat_empty,sat_pairSet,sat_all,sat_iff,sat_mem,
    sat_or,sat_pair,v3,v2,v1,v0,up4,up3,zeroAt,entryAt,exists_eq_left,oneEq]
  exact ⟨fun p => Sets.ext fun _ => (p _).trans mem_plus.symm,
    fun h _ => by rw [h,mem_plus]⟩

end ChoiceProofs.Logic.Paper
