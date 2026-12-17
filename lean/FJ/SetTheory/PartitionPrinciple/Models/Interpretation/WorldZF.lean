import FJ.SetTheory.PartitionPrinciple.Models.SymmetricNames.WorldTheorem
import FJ.SetTheory.PartitionPrinciple.Models.Interpretation.MaterialReplacement
import FJ.SetTheory.PartitionPrinciple.Models.Interpretation.WorldFoundation
import FJ.SetTheory.PartitionPrinciple.Models.Interpretation.WorldInfinity

/-! ZF with both schemas expressed for finite formulas with
parameters. Collection and partial Replacement are included.
The construction is conditional on a stock of original names,
ground closure and the indicated tests of the filter. -/
namespace Material
open Language
universe u
variable {V : Type u} [Language V]

structure ZF (V : Type u) [Language V] : Prop where
  ext : ∀ {a b : V}, (∀ z, z ∈ a ↔ z ∈ b) → a = b
  empty : ∃ e : V, ∀ x, x ∉ e
  pair : ∀ x y : V, ∃ w : V, ∀ z, z ∈ w ↔ z = x ∨ z = y
  union : Unions V
  power : Powers V
  infinity : Infinity V
  foundation : Foundation V
  separation : Separates V
  collection : Collects V
  replacement : Replaces V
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

variable {n : Nat}

structure Adequate (S : Shelf C) (R : Basis P C) (m : P → C) : Prop extends S.Closed R m where
  grand : S.Grand
  witnesses : S.Supply R
  count : S.old (constant omega)

theorem zf (k : S.Adequate R m) (a : S.Observed R m d on) (e : Ask.decided S R d) :
    Material.ZF (S.World on) := by
  obtain ⟨_,⟨z,_,empty⟩,_⟩ := infinite on k.count
  have u : Material.Separates (S.World on) := separate a e k.selects
  have v : Material.Collects (S.World on) := collect a e k.witnesses
  exact ⟨ext,⟨z,empty⟩,fun x y => ⟨two x y,hasTwo x y⟩,union k.grand u,
    power a k.powers,infinite on k.count,regular _ _,u,v,Material.replace u v⟩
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

variable {M N κ : Type 1} [Index M] [Capacity M]


open SymmetricTree Tree
namespace Setup
variable {S : Setup M N} {C : Type 1} [Action (permutations N) C]

open ProductName SymmetricTree.Name
namespace Families

theorem adequate (S : Setup M N) (κ : Type 1) :
    (scope M N (S.Forcing κ)).Adequate (atoms S.ground κ) mark :=
  ⟨closure S κ,grand,supplies _,constantSym Shelf.omega⟩
end Families
end Setup
end
end DiagramStage.Construction
open DiagramStage.Construction.Setup.Families

namespace SymmetricTree
open Tree Name
noncomputable section
variable {C : Type 1}
namespace Shelf
variable {S : Shelf C} {on : C → Prop}

open DiagramForcing LocalClasses ProductName
open LiftedProbe (Order)
open DiagramStage.Construction.Setup
open Material.Evidence
variable {D N κ P : Type 1} [Order D] [Order P]
  {A : Dictionary} {F : labels N → κ → Bool} {d : Cone D}
  {T : Shelf (Node D (labels N) κ)} {R : Basis P (Node D (labels N) κ)}
  {m : P → Node D (labels N) κ} {g : Cone P} {B : Roster D N}

theorem model (k : T.Adequate R m)
    (a : T.Observed R m g (ProductName.on F d)) (e : Ask.decided T R g)
    (z : Archive A F d T.old B) :
    Material.ZF (T.World (ProductName.on F d)) ∧
    ∃ _s : Material.Sets (T.World (ProductName.on F d)),
      Material.PP (T.World (ProductName.on F d)) ∧ ¬Material.FB (T.World (ProductName.on F d)) :=
  ⟨zf k a e,comparison k.toClosed a e z⟩
end Shelf
end
end SymmetricTree

#print axioms DiagramStage.Construction.Setup.Families.adequate
#print axioms SymmetricTree.Shelf.model
