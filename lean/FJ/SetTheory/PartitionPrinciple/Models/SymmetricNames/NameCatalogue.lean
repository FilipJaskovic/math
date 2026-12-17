import FJ.SetTheory.PartitionPrinciple.Models.SymmetricNames.AtomicCongruence

/-! Index all names of the original model by one set X and fix
one tree for each index. The interpreted stock contains alternative
tree presentations but every assertion on the catalogue itself
only ranges over the specified indices. -/
namespace SymmetricTree
open Tree Name
open DiagramForcing LocalClasses
open LiftedProbe (Order)
noncomputable section
variable {C X : Type 1}

structure Catalogue (C X : Type 1) where
  tree : X → Name C
  arity : X → Type 1
  guard : (i : X) → arity i → Option C
  child : (i : X) → arity i → X
  unroll : ∀ i, tree i = node (arity i) (guard i) (fun j => tree (child i j))
  duo : X → X → X
  duoEq : ∀ i j, both none (tree i) (tree j) ≈ₜ tree (duo i j)

namespace Catalogue

variable (B : Catalogue C X)
variable {P ι α : Type 1} [Order P] {R : Basis P C} {d : Cone P} {m : P → C}
  {s : ι → Option C} {x : ι → Name C} {t : α → Option C} {y : α → Name C}
  {n : Nat} {a b : X} {r w : Name C}


def lists (x : Name C) := ∃ i, x ≈ₜ B.tree i
def sub (i : X) (j : B.arity i) := B.tree (B.child i j)

theorem simple (i : X) : B.lists (B.tree i) := ⟨i,Eqv.refl _⟩

theorem replace (h : r ≈ₜ w) (u : B.lists w) : B.lists r := by
  obtain ⟨i,t⟩ := u
  exact ⟨i,h.trans t⟩

theorem split (h : node ι s x ≈ₜ B.tree a) :
    node ι s x ≈ₜ node (B.arity a) (B.guard a) (B.sub a) := by
  rwa [B.unroll a] at h

theorem descend (h : B.lists (node ι s x)) (i : ι) : B.lists (x i) := by
  obtain ⟨k,v⟩ := h
  obtain ⟨j,_,t⟩ := (matching.mp (B.split v)).1 i
  exact ⟨B.child k j,t⟩

def shelf : Shelf C where
  old := B.lists
  below := B.descend
  fork := by
    rintro x y ⟨i,h⟩ ⟨j,u⟩
    exact ⟨B.duo i j,(both_match h u).trans (B.duoEq i j)⟩

def entry (i : X) : B.shelf.Old := ⟨_,B.simple i⟩
def key (x : B.shelf.Old) : X := Classical.choose (show B.lists x.val from x.property)

theorem keyEq (x : B.shelf.Old) : x.val ≈ₜ B.tree (B.key x) :=
  Classical.choose_spec (show B.lists x.val from x.property)

def pair (i j : X) := B.duo (B.duo i i) (B.duo i j)

theorem pairEq (i j : X) : Tree.pair none (B.tree i) (B.tree j) ≈ₜ B.tree (B.pair i j) :=
  (both_match (B.duoEq i i) (B.duoEq i j)).trans (B.duoEq _ _)


variable {B}

def related (v : Fin n → B.shelf.Old) (e : Fin n → X) :=
  ∀ i, (v i).val ≈ₜ B.tree (e i)

def add (v : Fin n → X) (x : X) : Fin (n+1) → X := Fin.cases x v

theorem follow {v : Fin n → B.shelf.Old} {e : Fin n → X} {u : B.shelf.Old}
    (l : related v e) (r : u.val ≈ₜ B.tree a) :
    related (Shelf.push v u) (add e a) := by
  intro i
  cases i using Fin.cases with
  | zero => exact r
  | succ i =>
    simp only [Shelf.push,add,Fin.cases_succ]
    exact l i

theorem represents (v : Fin n → B.shelf.Old) : related v (fun i => B.key (v i)) :=
  fun i => B.keyEq (v i)

end Catalogue
end
end SymmetricTree

#print axioms SymmetricTree.Catalogue.shelf
