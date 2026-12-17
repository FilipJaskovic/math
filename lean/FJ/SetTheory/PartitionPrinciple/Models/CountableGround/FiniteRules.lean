import FJ.SetTheory.PartitionPrinciple.Models.CountableGround.ClosureRules

/-! Countably many rules of finite arity, on objects of arbitrary
universe. A term encodes a finite list of their outputs. -/
namespace CountableGround
open DiagramStage.Construction
noncomputable section
universe u v
variable {M A B : Type 1} {X : Type u} {Y : Type v}

open Closure (Bound)
namespace Finite

inductive Expr where
  | nil
  | cons (n : Nat) (args tail : Expr)

def code : Expr → Nat
  | .nil => 0
  | .cons n a b => (Hull.tag n (Hull.tag (code a) (code b)))+1

theorem determined (a b : Expr) (h : code a = code b) : a = b := by
  induction a generalizing b with
  | nil => cases b; rfl; cases h
  | cons n a b g e =>
    cases b with
    | nil => cases h
    | cons m t w =>
      obtain ⟨p,q⟩ := Hull.tagEq (Nat.succ.inj h)
      obtain ⟨u,v⟩ := Hull.tagEq q
      rw [p,g _ u,e _ v]

abbrev Rule (X : Type u) := List X → Nat → Option X
variable (f : Rule X)

def run : Expr → List X
  | .nil => []
  | .cons n a b => match f (run a) n with
    | none => []
    | some x => x :: run b

def keeps (p : X → Prop) (c : List X) := ∀ x, x ∈ c → p x
def closed (p : X → Prop) := ∀ c, keeps p c → ∀ n x, f c n = some x → p x
def range (x : X) := ∃ t, run f t = [x]

theorem combine (c : List X) (h : keeps (range f) c) : ∃ t, run f t = c := by
  induction c with
  | nil => exact ⟨.nil,rfl⟩
  | cons x c ih =>
    obtain ⟨t,e⟩ := h x (List.mem_cons_self ..)
    obtain ⟨s,d⟩ := ih (fun x l => h x (List.mem_cons_of_mem _ l))
    cases t with
    | nil => cases e
    | cons n a b =>
      rw [run] at e
      split at e
      · cases e
      rename_i y w
      have m := (List.cons.inj e).1
      exact ⟨.cons n a s,by rw [run,w,d,m]⟩

theorem complete : closed f (range f) := by
  intro c e n x h
  obtain ⟨t,rfl⟩ := combine f c e
  exact ⟨.cons n t .nil,by rw [run,h]; rfl⟩

theorem bound : Bound Nat (Subtype (range f)) := by
  refine ⟨fun x => code (Classical.choose x.property),?_⟩
  intro x y e
  have a := congrArg (run f) (determined _ _ e)
  rw [Classical.choose_spec x.property,Classical.choose_spec y.property] at a
  exact Subtype.ext (List.cons.inj a).1

end Finite
end
end CountableGround
#print axioms CountableGround.Finite.bound
