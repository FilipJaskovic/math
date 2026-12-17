import FJ.SetTheory.PartitionPrinciple.Models.SymmetricNames.WorldSeparation

/-! For Collection one witness suffices for each original branch
and marked condition admitting any. The old name can contain
additional candidates. Its construction need not depend on which
members of the original set will occur in the extension. -/
namespace Material
open Language
universe u
variable {V : Type u} [Language V]

def Binary (p : V → V → Prop) := Formula (bind current) (fun z => p z.1 z.2)

def Collects (V : Type u) [Language V] :=
  ∀ {p : V → V → Prop}, Binary p → ∀ a : V, ∃ b : V,
    ∀ u, u ∈ a → (∃ v, p u v) → ∃ v, v ∈ b ∧ p u v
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

open Material (Binary Collects)

def twoArgs {A : Type 2} (x y : A) := push (fun _ : Fin 1 => x) y

theorem binary {p : S.World on → S.World on → Prop} (h : Binary p) :
    ∃ f : Ask S 2, ∀ a b, p a b ↔ f.holds (twoArgs a b) := by
  obtain ⟨f,e⟩ := formula h (extra (w:=fun z (_ : Fin 1) => z)
    (by rintro _ rfl; exact ⟨0,fun _ => rfl⟩))
  exact ⟨f,fun a b => e (a,b)⟩

def Supply (S : Shelf C) (R : Basis P C) :=
  ∀ {ι : Type 1} {s : ι → Option C} {x : ι → Name C}
    (h : S.old (node ι s x)) (f : Ask S 2),
      ∃ (J : Type 1) (u : J → S.Old), S.old (Name.all (fun j => (u j).val)) ∧
      ∀ (i : ι) (p : P), (∃ y, f.force R (twoArgs ⟨x i,S.below h i⟩ y) p) →
        ∃ j, f.force R (twoArgs ⟨x i,S.below h i⟩ (u j)) p

theorem binaryTruth (a : Observed S R m d on) (z : Ask.decided S R d)
    (f : Ask S 2) (x y : S.Old) :
    (∃ p, d.seen p ∧ f.force R (twoArgs x y) p) ↔
      f.holds (twoArgs (interpret on x) (interpret on y)) := by
  rw [f.truth a z,twoArgs,env_push]
  exact Iff.rfl

theorem collect (a : Observed S R m d on) (z : Ask.decided S R d) (k : S.Supply R) :
    Collects (S.World on) := by
  intro v defined w
  obtain ⟨f,e⟩ := binary defined
  induction w using byName with | m t h =>
  cases t with | node ι s x =>
  obtain ⟨J,u,l,b⟩ := k h f
  refine ⟨obj on l,?_⟩
  rintro y g ⟨r,c⟩
  obtain ⟨i,_,rfl⟩ := (entry h).mp g
  induction r using byName with | m t p =>
  let o : S.Old := ⟨x i,S.below h i⟩
  obtain ⟨q,sq,gq⟩ := (binaryTruth a z f o ⟨t,p⟩).mpr ((e _ _).mp c)
  obtain ⟨j,wj⟩ := b i q ⟨⟨t,p⟩,gq⟩
  exact ⟨interpret on (u j),(entry l).mpr ⟨j,trivial,rfl⟩,
    (e _ _).mpr ((binaryTruth a z f o (u j)).mp ⟨q,sq,wj⟩)⟩
end Shelf
end
end SymmetricTree

#print axioms SymmetricTree.Shelf.collect
