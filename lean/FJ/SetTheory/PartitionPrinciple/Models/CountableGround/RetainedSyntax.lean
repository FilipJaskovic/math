import FJ.SetTheory.PartitionPrinciple.Models.CountableGround.RetainedReading

/-! Close the retained parameters under the finitely many
constructors of the formula language. -/
namespace CountableGround
open DiagramForcing LocalClasses
open DiagramStage.Construction
open LiftedProbe (Order)
open Closure (Bound)
noncomputable section
variable [DiagramStage.Construction.ArraySize]
universe u v
variable {X : Type u} {Y : Type v} {D I A : Type 1} [Order D]

namespace Event

variable {Z : Type 2}

open SymmetricTree Tree Name
variable {P C ι α : Type 1} [Order P]

namespace Stage
variable {e : State D I} {L : Stage D I P C} {s : ι → Option C} {x : ι → Name C}
  {t : α → Option C} {y : α → Name C} {a b : Name C}
variable {S : Shelf C}
open Shelf
variable {n : Nat}

theorem oldEvent {T : S.Old → State D I → Prop} (h : ∀ x, Possible (T x)) :
    Possible (fun e => ∀ x, has₁ e x.val → T x e) :=
  Possible.key (fun x : S.Old => key₁ x.val)
    (fun _ _ r => Subtype.ext (distinct₁ r)) h

def selected (e : State D I) (v : Fin n → S.Old) := ∀ i, has₁ e (v i).val

theorem vectorEvent {T : (Fin n → S.Old) → State D I → Prop}
    (h : ∀ v, Possible (T v)) :
    Possible (fun e => ∀ v, selected e v → T v e) := by
  induction n with
  | zero =>
    let w := fun i : Fin 0 => i.elim0 (α:=S.Old)
    exact (h w).map fun _ k v _ => by
      have r : w = v := funext fun i => Fin.elim0 i
      exact r ▸ k
  | succ n ih =>
    have g (x : S.Old) := ih (T:=fun v => T (push v x)) (fun v => h _)
    apply (oldEvent g).map
    intro e t v s
    have r : push (fun i : Fin n => v i.succ) (v 0) = v := by
      funext i
      cases i using Fin.cases <;> simp [push]
    rw [← r]
    exact t _ (s 0) _ fun i => s i.succ

theorem selected.push {v : Fin n → S.Old} (s : selected e v)
    {a : S.Old} (u : has₁ e a.val) : selected e (Shelf.push v a) := by
  intro i
  cases i using Fin.cases with
  | zero => exact u
  | succ j => simpa [Shelf.push] using s j

structure Symbols (S : Shelf C) (e : State D I) (n : Nat) : Prop where
  lit : ∀ a : S.Old, has₁ e a.val → has₁ e (Expr.lit (n:=n) a)
  var : ∀ i : Fin n, has₁ e (Expr.var (S:=S) i)
  tuple : ∀ x y : Expr S n, has₁ e x → has₁ e y → has₁ e (Expr.tuple x y)
  mem : ∀ x y : Expr S n, has₁ e x → has₁ e y → has₁ e (Ask.mem x y)
  eq : ∀ x y : Expr S n, has₁ e x → has₁ e y → has₁ e (Ask.eq x y)
  both : ∀ x y : Ask S n, has₁ e x → has₁ e y → has₁ e (Ask.both x y)
  neg : ∀ x : Ask S n, has₁ e x → has₁ e (Ask.neg x)
  ex : ∀ x : Ask S (n+1), has₁ e x → has₁ e (Ask.ex x)

theorem symbols (S : Shelf C) (n : Nat) :
    Possible (fun e : State D I => Symbols S e n) := by
  have b : Size Nat (Fin n) := ⟨Fin.val,fun _ _ h => Fin.ext h⟩
  have t := oldEvent (S:=S) (D:=D) (I:=I) fun a => Possible.haveAt₁ (Expr.lit (n:=n) a)
  have v := Possible.all (D:=D) (I:=I) b fun i => Possible.haveAt₁ (Expr.var (S:=S) i)
  have w := Possible.each₁ (D:=D) (I:=I) fun x : Expr S n =>
    Possible.each₁ fun y : Expr S n =>
      (Possible.haveAt₁ (Expr.tuple x y)).and
        ((Possible.haveAt₁ (Ask.mem x y)).and (Possible.haveAt₁ (Ask.eq x y)))
  have a := Possible.each₁ (D:=D) (I:=I) fun x : Ask S n =>
    (Possible.haveAt₁ (Ask.neg x)).and
      (Possible.each₁ fun y => Possible.haveAt₁ (Ask.both x y))
  have z := Possible.each₁ (D:=D) (I:=I) fun x : Ask S (n+1) =>
    Possible.haveAt₁ (Ask.ex x)
  apply (t.and (v.and (w.and (a.and z)))).map
  rintro e ⟨l,u,f,g,h⟩
  exact ⟨l,u,fun x y b c => (f x b y c).1,fun x y b c => (f x b y c).2.1,
    fun x y b c => (f x b y c).2.2,fun x y b c => (g x b).2 y c,
    fun x b => (g x b).1,h⟩

end Stage
end Event
end
end CountableGround
#print axioms CountableGround.Event.Stage.symbols
#print axioms CountableGround.Event.Stage.vectorEvent
