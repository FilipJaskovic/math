import FJ.SetTheory.PartitionPrinciple.Models.SymmetricNames.WorldSeparation
import FJ.SetTheory.PartitionPrinciple.Forcing.Ground.GroundCollection

/-! A symmetric name for a set that bounds the union:
take all grandchildren, together with their translates. Filter
the resulting set by the two membership tests in the model. -/
namespace Material
open Language
universe u
variable {V : Type u} [Language V]

def Unions (V : Type u) [Language V] :=
  ∀ x : V, ∃ y : V, ∀ z, z ∈ y ↔ ∃ a, a ∈ x ∧ z ∈ a
end Material
namespace SymmetricTree
open Tree Name
noncomputable section
variable {C : Type 1}
namespace Shelf
variable {S : Shelf C} {on : C → Prop}

def branches : Name C → Type 1
  | node ι _ _ => ι

def part : (x : Name C) → branches x → Name C
  | node _ _ u,i => u i

def Grand (S : Shelf C) :=
  ∀ {ι : Type 1} {s : ι → Option C} {x : ι → Name C}, S.old (node ι s x) →
    ∃ (J : Type 1) (y : J → S.Old), S.old (Name.all (fun j => (y j).val)) ∧
    ∀ i k, ∃ j, (y j).val = part (x i) k

theorem desc {v : Name C} (h : S.old v) (i : branches v) : S.old (part v i) := by
  cases v
  exact S.below h i

theorem step {v : Name C} (h : S.old v) {z : S.World on} (a : z ∈ obj on h) :
    ∃ i, z = obj on (desc h i) := by
  cases v
  obtain ⟨i,_,e⟩ := (entry h).mp a
  exact ⟨i,e⟩

open Material (Term)
theorem union (g : S.Grand) (k : Material.Separates (S.World on)) :
    Material.Unions (S.World on) := by
  intro w
  induction w using byName with | m t h =>
  cases t with | node ι s x =>
  obtain ⟨J,y,v,e⟩ := g h
  let target (z : S.World on) := ∃ u, u ∈ obj on h ∧ z ∈ u
  have r : Material.Formula Material.current target :=
    .ex (.and (.mem Term.last (.param _)) (.mem Term.start.prev Term.last))
  obtain ⟨l,b⟩ := k r (obj on v)
  refine ⟨l,fun z => (b z).trans (and_iff_right_of_imp ?_)⟩
  rintro ⟨u,a,t⟩
  obtain ⟨i,_,rfl⟩ := (entry h).mp a
  obtain ⟨n,rfl⟩ := step (S.below h i) t
  obtain ⟨j,f⟩ := e i n
  exact (entry v).mpr ⟨j,trivial,(same _ _).mpr (by rw [f])⟩
end Shelf
end
end SymmetricTree


namespace DiagramStage.Construction
open LiftedProbe (Order)
open HorizontalProbe (Monoid)
open DiagramStage.System (source endpt root)
open DiagramForcing DiagramSelection LocalClasses
open Ground (Above)
noncomputable section

variable {M N κ : Type 1} [Capacity M]


open SymmetricTree Tree
namespace Setup
variable {C : Type 1} [Action (permutations N) C]

open ProductName SymmetricTree.Name
namespace Families

open SymmetricTree.Shelf (Old Expr Ask push)
variable {n : Nat}

theorem grand : (scope M N C).Grand := by
  intro ι s x h
  let U := (i : ι) × Shelf.branches (x i)
  let y : U → (scope M N C).Old := fun j =>
    ⟨_,Shelf.desc ((scope M N C).below h j.1) j.2⟩
  refine ⟨U × permutations N,fun j => turn (y j.1) j.2,circulate y,?_⟩
  exact fun i k => ⟨(⟨i,k⟩,1),move_one _⟩
end Families
end Setup
end
end DiagramStage.Construction
open DiagramStage.Construction.Setup.Families

#print axioms grand
#print axioms SymmetricTree.Shelf.union
