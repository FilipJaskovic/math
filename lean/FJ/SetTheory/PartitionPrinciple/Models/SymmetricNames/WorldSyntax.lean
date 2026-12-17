import FJ.SetTheory.PartitionPrinciple.Models.SymmetricNames.WorldReading

/-! A finite first-order syntax with parameters among the original
names. Environments are finite tuples. The existential quantifier
will range over just this stock when we form its forcing predicate. -/
namespace SymmetricTree
open Tree Name
noncomputable section
variable {C : Type 1}
namespace Shelf
variable {S : Shelf C} {on : C → Prop}

variable {n : Nat}

abbrev Old (S : Shelf C) := Subtype S.old

def push {A : Type 2} (v : Fin n → A) (x : A) : Fin (n+1) → A :=
  Fin.cases x v

def interpret (on : C → Prop) (x : S.Old) := obj on x.property

def env (on : C → Prop) (v : Fin n → S.Old) : Fin n → S.World on :=
  fun i => interpret on (v i)

theorem env_push (v : Fin n → S.Old) (x : S.Old) :
    env on (push v x) = push (env on v) (interpret on x) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ k => simp only [env,push,Fin.cases_succ]

inductive Expr (S : Shelf C) (n : Nat) : Type 2 where
  | lit : S.Old → Expr S n
  | var : Fin n → Expr S n
  | tuple : Expr S n → Expr S n → Expr S n

def build (a b : S.Old) : S.Old :=
  ⟨Tree.pair none a.val b.val,S.fork (S.fork a.property a.property) (S.fork a.property b.property)⟩

namespace Expr
def name : Expr S n → (Fin n → S.Old) → S.Old
  | lit a,_ => a
  | var i,v => v i
  | tuple x y,v => build (name x v) (name y v)

def eval : Expr S n → (Fin n → S.World on) → S.World on
  | lit a,_ => interpret on a
  | var i,v => v i
  | tuple x y,v => Material.Language.pair (eval x v) (eval y v)

theorem actual (e : Expr S n) (v : Fin n → S.Old) :
    e.eval (env on v) = interpret on (e.name v) := by
  induction e with
  | lit => rfl
  | var => rfl
  | tuple x y h k =>
    rw [eval,h,k,name]
    rfl

end Expr

inductive Ask (S : Shelf C) : Nat → Type 2 where
  | mem {n : Nat} : Expr S n → Expr S n → Ask S n
  | eq {n : Nat} : Expr S n → Expr S n → Ask S n
  | both {n : Nat} : Ask S n → Ask S n → Ask S n
  | neg {n : Nat} : Ask S n → Ask S n
  | ex {n : Nat} : Ask S (n+1) → Ask S n

namespace Ask

def holds : {n : Nat} → Ask S n → (Fin n → S.World on) → Prop
  | _,mem x y,v => x.eval v ∈ y.eval v
  | _,eq x y,v => x.eval v = y.eval v
  | _,both f g,v => holds f v ∧ holds g v
  | _,neg f,v => ¬holds f v
  | _,ex f,v => ∃ a, holds f (push v a)

end Ask
end Shelf
end
end SymmetricTree

#print axioms SymmetricTree.Shelf.Expr.actual
