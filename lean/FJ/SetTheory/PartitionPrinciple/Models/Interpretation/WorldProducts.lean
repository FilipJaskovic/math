import FJ.SetTheory.PartitionPrinciple.Models.SymmetricNames.WorldPower
import FJ.SetTheory.PartitionPrinciple.Models.SymmetricNames.WorldPairing

/-! Get the Cartesian product by Separation in a double power
set. Extensionality makes both operations single valued. -/
namespace Material
open Language
universe u
variable {V : Type u} [Language V]

def Separates (V : Type u) [Language V] :=
  ∀ {p : V → Prop}, Formula current p →
    ∀ x : V, ∃ y : V, ∀ z, z ∈ y ↔ z ∈ x ∧ p z

def Powers (V : Type u) [Language V] :=
  ∀ x : V, ∃ y : V, ∀ z, z ∈ y ↔ sub z x

def factors (x y z : V) := ∃ i j, i ∈ x ∧ j ∈ y ∧ z = pair i j

theorem definable (x y : V) : Formula current (factors x y) :=
  .ex (.ex (.and (.mem Term.last.prev (.param _))
    (.and (.mem .last (.param _)) (.eq Term.start.prev.prev (.pair Term.last.prev .last)))))

variable [Pairing V]

theorem containPair {x y z : V} (a : x ∈ z) (b : y ∈ z) :
    sub (Pairing.two x y) z := by
  intro i t
  rcases Pairing.mem.mp t with rfl|rfl
  · exact a
  exact b

theorem products (f : Powers V) (s : Separates V) (x y : V) :
    ∃ w : V, ∀ z, z ∈ w ↔ factors x y z := by
  obtain ⟨u,a,b⟩ := Pairing.merge x y
  obtain ⟨v,c⟩ := f u
  obtain ⟨t,h⟩ := f v
  obtain ⟨w,e⟩ := s (definable x y) t
  refine ⟨w,fun z => (e z).trans (and_iff_right_of_imp ?_)⟩
  rintro ⟨i,j,l,m,rfl⟩
  rw [Pairing.eq,h]
  exact containPair ((c _).mpr (containPair (a i l) (a i l)))
    ((c _).mpr (containPair (a i l) (b j m)))

/-- These descriptions in the ambient theory are unique by extensionality. -/
theorem operations (f : Powers V) (s : Separates V)
    (e : ∀ {a b : V}, (∀ z, z ∈ a ↔ z ∈ b) → a = b) :
    Nonempty (Sets V) :=
  ⟨{ ext := e
     prod := fun a b => Classical.choose (products f s a b)
     prod_mem := fun {z a b} => Classical.choose_spec (products f s a b) z
     power := fun a => Classical.choose (f a)
     power_mem := fun {z a} => Classical.choose_spec (f a) z
     separate := s }⟩
end Material
namespace SymmetricTree
open Tree Name
noncomputable section
variable {C : Type 1}
namespace Shelf
variable {S : Shelf C} {on : C → Prop}

open DiagramForcing LocalClasses
open LiftedProbe (Order)
variable {P ι α : Type 1} [Order P] {R : Basis P C} {d : Cone P} {m : P → C}
  {s : ι → Option C} {x : ι → Name C} {t : α → Option C} {y : α → Name C}

open Material
theorem laws (a : S.Observed R m d on) (b : S.Bounded R m)
    (u : S.Merges) (s : Separates (S.World on)) : Nonempty (Sets (S.World on)) := by
  letI := pairing S on u
  exact operations (power a b) s ext
end Shelf
end
end SymmetricTree

#print axioms SymmetricTree.Shelf.laws
