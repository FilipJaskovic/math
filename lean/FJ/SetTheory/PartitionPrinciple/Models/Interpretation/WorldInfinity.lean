import FJ.SetTheory.PartitionPrinciple.Models.Interpretation.WorldUnion

/-! The check name for the natural numbers, with the usual
von Neumann successors. Only this one ground constant is needed. -/
namespace Material
open Language
universe u
variable {V : Type u} [Language V]

def Infinity (V : Type u) [Language V] := ∃ x : V,
  (∃ e, e ∈ x ∧ ∀ z, z ∉ e) ∧
    ∀ a, a ∈ x → ∃ b, b ∈ x ∧ ∀ z, z ∈ b ↔ z ∈ a ∨ z = a
end Material
namespace SymmetricTree
open Tree Name
noncomputable section
variable {C : Type 1}
namespace Shelf
variable {S : Shelf C} {on : C → Prop}

def number (n : Nat) : Pure :=
  node (ULift.{1} (Fin n)) (fun _ => PUnit.unit) (fun i => number i.down.val)
termination_by n
decreasing_by exact i.down.isLt

def omega : Pure := node (ULift.{1} Nat) (fun _ => PUnit.unit) (fun i => number i.down)

theorem children {n : Nat} {z : S.World on} (k : S.old (constant (number n)))
    (f : ∀ i, S.old (constant (number i))) :
    z ∈ obj on k ↔ ∃ i, i < n ∧ z = obj on (f i) := by
  generalize e : number n = b at k
  have a : b = node (ULift.{1} (Fin n)) (fun _ => PUnit.unit) (fun i => number i.down.val) :=
    e.symm.trans (number.eq_1 n)
  clear e
  subst b
  refine (entry k).trans ?_
  constructor
  · rintro ⟨i,_,t⟩
    exact ⟨i.down.val,i.down.isLt,t⟩
  rintro ⟨i,h,u⟩
  exact ⟨⟨⟨i,h⟩⟩,trivial,u⟩

theorem infinite (on : C → Prop) (h : S.old (constant omega)) :
    Material.Infinity (S.World on) := by
  have f : ∀ i, S.old (constant (number i)) := fun i => S.below h ⟨i⟩
  have inO (i : Nat) : obj on (f i) ∈ obj on h := (entry h).mpr ⟨⟨i⟩,trivial,rfl⟩
  refine ⟨obj on h,⟨_,inO 0,?_⟩,?_⟩
  · intro z k
    obtain ⟨i,l,_⟩ := (children (f 0) f).mp k
    exact Nat.not_lt_zero i l
  intro a k
  obtain ⟨⟨n⟩,_,rfl⟩ := (entry h).mp k
  refine ⟨_,inO (n+1),fun z => ?_⟩
  change z ∈ obj on (f (n+1)) ↔ z ∈ obj on (f n) ∨ z = obj on (f n)
  rw [children _ f,children _ f]
  constructor
  · rintro ⟨i,l,t⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with m|rfl
    · exact .inl ⟨i,m,t⟩
    exact .inr t
  rintro (⟨i,l,t⟩|u)
  · exact ⟨i,Nat.lt_succ_of_lt l,t⟩
  exact ⟨n,Nat.lt_succ_self n,u⟩
end Shelf
end
end SymmetricTree

#print axioms SymmetricTree.Shelf.infinite
