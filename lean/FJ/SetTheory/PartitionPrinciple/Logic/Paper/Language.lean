import FJ.SetTheory.PartitionPrinciple.Logic.ProofPrinciples
import FJ.SetTheory.PartitionPrinciple.Models.SeparationZF

/-! Evaluate a formula before choosing the enumeration of the model.
The transfer to the pure membership language uses Listing.truth. -/

namespace ChoiceProofs.Logic.Paper
open SymmetricTree.Shelf (push)
open Material (Language Pairing Sets)
open Material.Language Material.Sets
open Formula
variable {V : Type 2} [Language V] {n : Nat} {v : Fin n → V}

def Sat (p : Formula n) (w : Fin n → V) := p.translate.eval w

omit [Language V] in
theorem entryAt (w : Fin n → V) (x : V) (i : Fin n) :
    push w x i.succ = w i := by simp [push]

omit [Language V] in
theorem zeroAt (w : Fin n → V) (x : V) : push w x 0 = x := rfl

theorem sat_mem (i j : Fin n) : Sat (.mem i j) v ↔ v i ∈ v j := Iff.rfl
theorem sat_eq (i j : Fin n) : Sat (.eq i j) v ↔ v i = v j := Iff.rfl
theorem sat_and (p q : Formula n) : Sat (p.and q) v ↔ Sat p v ∧ Sat q v := Iff.rfl
theorem sat_neg (p : Formula n) : Sat p.neg v ↔ ¬ Sat p v := Iff.rfl
theorem sat_ex (p : Formula (n+1)) : Sat p.ex v ↔ ∃ x, Sat p (push v x) := Iff.rfl

theorem sat_or (p q : Formula n) : Sat (p.or q) v ↔ Sat p v ∨ Sat q v := by
  simp only [Formula.or,sat_neg,sat_and]
  exact ⟨fun h => Classical.or_iff_not_imp_left.mpr (fun a =>
    Classical.byContradiction fun b => h ⟨a,b⟩),fun h k => h.elim k.1 k.2⟩

theorem sat_imp (p q : Formula n) : Sat (p.imp q) v ↔ (Sat p v → Sat q v) := by
  simp only [imp,sat_neg,sat_and]
  exact ⟨fun h a => Classical.byContradiction fun b => h ⟨a,b⟩,
    fun h k => k.2 (h k.1)⟩

theorem sat_iff (p q : Formula n) : Sat (p.iff q) v ↔ (Sat p v ↔ Sat q v) := by
  simp only [Formula.iff,sat_and,sat_imp]
  exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.mp,h.mpr⟩⟩

theorem sat_all (p : Formula (n+1)) : Sat p.all v ↔ ∀ x, Sat p (push v x) := by
  simp only [Formula.all,sat_neg,sat_ex]
  exact ⟨fun h x => Classical.byContradiction fun k => h ⟨x,k⟩,fun h ⟨x,k⟩ => k (h x)⟩

def subset (x y : Fin n) : Formula n := .all ((mem v0 x.succ).imp (mem v0 y.succ))

theorem sat_subset (x y : Fin n) : Sat (subset x y) v ↔ Material.sub (v x) (v y) := by
  simp only [subset,sat_all,sat_imp,sat_mem,v0,zeroAt,entryAt,Material.sub]

variable [Sets V] [Pairing V]

theorem sat_pairSet (z x y : Fin n) : Sat (pairSet z x y) v ↔
    v z = Pairing.two (v x) (v y) := by
  simp only [pairSet,sat_all,sat_iff,sat_mem,sat_or,sat_eq,v0,zeroAt,entryAt]
  exact ⟨fun p => Sets.ext fun _ => (p _).trans Pairing.mem.symm,
    fun h _ => by rw [h, Pairing.mem]⟩

theorem sat_pair (z x y : Fin n) : Sat (kuratowski z x y) v ↔
    v z = pair (v x) (v y) := by
  simp only [kuratowski,sat_all,sat_iff,sat_mem,sat_or,sat_pairSet,v0,zeroAt,entryAt]
  rw [Pairing.eq]
  exact ⟨fun p => Sets.ext fun _ => (p _).trans Pairing.mem.symm,
    fun h _ => by rw [h,Pairing.mem]⟩

theorem sat_entry (f x y : Fin n) : Sat (entry f x y) v ↔
    Material.edge (v f) (v x) (v y) := by
  simp only [entry,sat_ex,sat_and,sat_mem,sat_pair,v0,zeroAt,entryAt]
  exact ⟨fun ⟨_,k,h⟩ => (show pair (v x) (v y) ∈ v f from h ▸ k), fun k => ⟨_,k,rfl⟩⟩

end ChoiceProofs.Logic.Paper
