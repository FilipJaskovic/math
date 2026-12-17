import FJ.SetTheory.PartitionPrinciple.Models.Interpretation.WorldZF
import FJ.SetTheory.PartitionPrinciple.Forcing.Ground.BinaryClosure

/-! External construction for a countable ground. Enumerate
the indicated dense tests. No assumption that they exhaust the
subsets of the poset in the ambient universe is made. -/
namespace CountableGround
open DiagramForcing LocalClasses
open LiftedProbe (Order)
open HorizontalSuffix (Thin)
noncomputable section
variable {D I κ P K : Type 1}

def Small (X : Type 1) := HorizontalSuffix.Thin (fun _ : X => True)

def reaches {X : Type 1} (le : X → X → Prop) (A : X → Prop) :=
  ∀ x, ∃ y, le x y ∧ A y

structure Schedule (X : Type 1) (le : X → X → Prop) where
  tested : (X → Prop) → Prop
  dense : ∀ A, tested A → reaches le A

namespace Schedule
variable {X : Type 1} {le : X → X → Prop} (T : Schedule X le)

def met (f : X → Prop) := ∀ A, T.tested A → ∃ x, f x ∧ A x

def plus (U : Schedule X le) : Schedule X le where
  tested A := T.tested A ∨ U.tested A
  dense A k := k.elim (T.dense A) (U.dense A)

theorem both {U : Schedule X le} {f} (e : (T.plus U).met f) : T.met f ∧ U.met f :=
  ⟨fun _ h => e _ (.inl h),fun _ h => e _ (.inr h)⟩

def all (X : Type 1) (le : X → X → Prop) : Schedule X le where
  tested A := reaches le A
  dense _ h := h

end Schedule

structure Tests (X : Type 1) (le : X → X → Prop) extends Schedule X le where
  small : HorizontalSuffix.Thin tested

namespace Tests
variable {X : Type 1} {le : X → X → Prop} (T : Tests X le)

def plus (U : Tests X le) : Tests X le where
  toSchedule := T.toSchedule.plus U.toSchedule
  small := T.small.union U.small

theorem both {U : Tests X le} {f} (e : (T.plus U).met f) : T.met f ∧ U.met f :=
  T.toSchedule.both (U:=U.toSchedule) e

theorem list (refl : ∀ x, le x x) (u : X) :
    ∃ v : Nat → X, (∀ n, le (v n) (v (n+1))) ∧ T.met (fun x => ∃ n, x = v n) := by
  classical
  obtain ⟨r,c⟩ := T.small
  have step (n : Nat) (x : X) :
      ∃ y, le x y ∧ ∀ A, T.tested A → r n = some A → A y := by
    cases r n with
    | none => exact ⟨x,refl x,by nofun⟩
    | some A =>
      by_cases h : T.tested A
      · obtain ⟨y,e,v⟩ := T.dense A h x
        exact ⟨y,e,by intro B k s; cases s; exact v⟩
      exact ⟨x,refl x,by intro B k s; cases s; exact (h k).elim⟩
  let v : Nat → X := Nat.rec u (fun n x => Classical.choose (step n x))
  have ok (n : Nat) : le (v n) (v (n+1)) ∧
      ∀ A, T.tested A → r n = some A → A (v (n+1)) :=
    Classical.choose_spec (step n (v n))
  refine ⟨v,fun n => (ok n).1,?_⟩
  intro A h
  obtain ⟨n,e⟩ := c A h
  exact ⟨_,⟨n+1,rfl⟩,(ok n).2 A h e⟩

end Tests
end
end CountableGround

#print axioms CountableGround.Tests.list
