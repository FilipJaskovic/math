import FJ.SetTheory.PartitionPrinciple.Models.SymmetricNames.WorldCuts

/-! All traces of old names on the branches of a given name
lie in the old power set of a single product. The full collection
of predicates in an outer model is not used. -/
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

def trace (R : Basis P C) (x : ι → Name C) (v : Name C) (i : ι) (p : P) :=
  (R.mem (x i) v).holds p

def Bounded (S : Shelf C) (R : Basis P C) (m : P → C) :=
  ∀ {ι : Type 1} {s : ι → Option C} {x : ι → Name C}, S.old (node ι s x) →
    ∃ (J : Type 1) (t : J → ι → P → Prop),
      S.old (Name.all (fun j => cut R m s x (t j))) ∧
      ∀ v, S.old v → ∃ j, t j = trace R x v

variable (a : Observed S R m d on)
    (h : S.old (node ι s x)) {b : S.World on}

include a h in
theorem intersect {v : Name C} (k : S.old v)
    (u : S.old (cut R m s x (trace R x v))) :
    b ∈ obj on u ↔ b ∈ obj on h ∧ b ∈ obj on k := by
  apply filter a h u (fun i _ _ r => (R.mem (x i) v).stronger r) (· ∈ obj on k)
  intro i
  exact a.mem (S.below h i) k

include a in
theorem power (bnd : Bounded S R m) (w : S.World on) :
    ∃ y : S.World on, ∀ z, z ∈ y ↔ Material.sub z w := by
  induction w using byName with | m u h =>
  cases u with | node ι s x =>
  obtain ⟨J,t,f,k⟩ := bnd h
  refine ⟨obj on f,fun z => ?_⟩
  refine (entry f).trans ?_
  constructor
  · rintro ⟨i,_,rfl⟩
    exact restrict a h (S.below f i)
  induction z using byName with | m v r =>
  intro sub
  obtain ⟨j,e⟩ := k v r
  refine ⟨j,trivial,?_⟩
  have z : ∀ (T : ι → P → Prop), T = trace R x v →
      ∀ z : S.old (cut R m s x T), obj on r = obj on z := by
    rintro _ rfl z
    apply ext
    intro y
    exact (intersect a h r z).trans (and_iff_right_of_imp (sub y)) |>.symm
  exact z _ e (S.below f j)
end Shelf
end
end SymmetricTree

#print axioms SymmetricTree.Shelf.power
