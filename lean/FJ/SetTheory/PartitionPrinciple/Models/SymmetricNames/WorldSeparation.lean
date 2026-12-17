import FJ.SetTheory.PartitionPrinciple.Models.SymmetricNames.WorldEncoding
import FJ.SetTheory.PartitionPrinciple.Models.SymmetricNames.WorldTruth
import FJ.SetTheory.PartitionPrinciple.Models.Interpretation.WorldProducts

/-! Separation on the quotient. A single name made from
the original branches and a finite formula suffices, even
when that formula quantifies over the whole model. -/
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

def onBranch (R : Basis P C) (h : S.old (node ι s x))
    (f : Ask S 1) (i : ι) : P → Prop :=
  f.force R (fun _ => ⟨x i,S.below h i⟩)

def Selections (S : Shelf C) (R : Basis P C) (m : P → C) :=
  ∀ {ι : Type 1} {s : ι → Option C} {x : ι → Name C}
    (h : S.old (node ι s x)) (f : Ask S 1),
      S.old (cut R m s x (onBranch R h f))

theorem separate (a : Observed S R m d on) (z : Ask.decided S R d) (k : S.Selections R m) :
    Material.Separates (S.World on) := by
  intro q defined w
  obtain ⟨f,e⟩ := unary defined
  induction w using byName with | m u h =>
  cases u with | node ι s x =>
  refine ⟨obj on (k h f),fun b =>
    filter a h (k h f) (fun i _ _ t => f.up t) q ?_⟩
  intro i
  exact (f.truth a z (fun _ => ⟨x i,S.below h i⟩)).trans (e _).symm

structure Closed (S : Shelf C) (R : Basis P C) (m : P → C) : Prop where
  join : S.Merges
  powers : S.Bounded R m
  selects : S.Selections R m

theorem structureAt (a : Observed S R m d on) (z : Ask.decided S R d) (k : S.Closed R m) :
    Nonempty (Material.Pairing (S.World on)) ∧ Nonempty (Material.Sets (S.World on)) :=
  ⟨⟨pairing _ _ k.join⟩,laws a k.powers k.join (separate a z k.selects)⟩
end Shelf
end
end SymmetricTree

#print axioms SymmetricTree.Shelf.structureAt
