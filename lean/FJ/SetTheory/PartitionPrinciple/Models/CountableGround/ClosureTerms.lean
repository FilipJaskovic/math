import FJ.SetTheory.PartitionPrinciple.Models.CountableGround.ClosedHull

/-! A bound for the closure of a set under operations of countable arity.
The input universe can be larger than the alphabet. -/
namespace CountableGround
open DiagramStage.Construction
noncomputable section
universe u v
variable {M A B : Type 1} {X : Type u} {Y : Type v}

namespace Closure

inductive Term (M : Type 1) : Type 1 where
  | empty
  | step (m : M) (a : Nat → Term M)

namespace Term
def read : Term M → List Nat → Option M
  | .empty,_ => none
  | .step m _,[] => some m
  | .step _ a,i :: p => read (a i) p

theorem unique (a b : Term M) (h : read a = read b) : a = b := by
  induction a generalizing b with
  | empty =>
    cases b
    · rfl
    have r := congrFun h []
    simp only [read] at r
    cases r
  | step m a k =>
    cases b with
    | empty => have r := congrFun h []; simp [read] at r
    | step n b =>
      have e : m = n := Option.some.inj (congrFun h [])
      exact congr (congrArg step e) (funext fun i =>
        k i (b i) (funext fun p => congrFun h (i::p)))

def digit : List Nat → Nat
  | [] => 0
  | i :: t => (Hull.tag i (digit t))+1

theorem one (a b : List Nat) (e : digit a = digit b) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b
    · rfl
    cases e
  | cons i t h =>
    cases b with
    | nil => cases e
    | cons j w =>
      have a := Hull.tagEq (Nat.succ.inj e)
      exact congr (congrArg List.cons a.1) (h w a.2)

theorem small (M : Type 1) [Capacity M] : Size M (Term M) :=
  ((Size.same M).option.family (L:=List Nat) ⟨digit,fun _ _ => one _ _⟩).via
    read (fun _ _ => unique _ _)
end Term

abbrev Rule (M : Type 1) (X : Type u) := (Nat → Option X) → M → Option X
variable (f : Rule M X)

def run : Term M → Option X
  | .empty => none
  | .step m a => f (fun i => run (a i)) m

def keeps (p : X → Prop) (c : Nat → Option X) :=
  ∀ i x, c i = some x → p x

def closed (p : X → Prop) :=
  ∀ c, keeps p c → ∀ m x, f c m = some x → p x

def range (x : X) := ∃ t, run f t = some x

theorem complete : closed f (range f) := by
  intro c k m x u
  have t (i) : ∃ a, run f a = c i := by
    cases e : c i with
    | none => exact ⟨.empty,rfl⟩
    | some y => exact k i y e
  let l := fun i => Classical.choose (t i)
  refine ⟨.step m l,?_⟩
  rw [run,show (fun i => run f (l i)) = c from funext (fun i => Classical.choose_spec (t i))]
  exact u

def Bound (M : Type _) (Y : Type v) := ∃ d : Y → M, Function.Injective d

theorem bound [Capacity M] : Bound M (Subtype (range f)) := by
  obtain ⟨g,l⟩ := Term.small M
  refine ⟨fun x => g (Classical.choose x.property),?_⟩
  intro x y e
  have a := congrArg (run f) (l e)
  rw [Classical.choose_spec x.property,Classical.choose_spec y.property] at a
  exact Subtype.ext (Option.some.inj a)
end Closure
end
end CountableGround

#print axioms CountableGround.Closure.bound
