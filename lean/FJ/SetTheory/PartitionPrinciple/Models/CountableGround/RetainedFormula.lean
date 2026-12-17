import FJ.SetTheory.PartitionPrinciple.Models.CountableGround.RetainedSyntax

/-! Retain witnesses for existential quantifiers. In particular the
formula may mention any finite list of retained parameters. -/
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


structure Calm (L : Stage D I P C) (S : Shelf C) (e : State D I) : Prop where
  shape : Shape C e
  symbols : ∀ n, Symbols S e n
  eq : ∀ a b : Name C, has₁ e a → has₁ e b →
    (Basis.reads (L.filter e) (L.basis.eq a b) ↔ L.value e a ≈ₜ L.value e b)
  mem : ∀ a b : Name C, has₁ e a → has₁ e b →
    (Basis.reads (L.filter e) (L.basis.mem a b) ↔ Member (L.value e a) (L.value e b))
  neg : ∀ {n} (f : Ask S n), has₁ e f → ∀ v, selected e v →
    (L.finds e (f.neg.force L.basis v) ↔ ¬L.finds e (f.force L.basis v))
  witness : ∀ {n} (f : Ask S (n+1)), has₁ e f → ∀ v, selected e v →
    L.finds e (f.ex.force L.basis v) →
    ∃ a : S.Old, has₁ e a.val ∧ L.finds e (f.force L.basis (push v a))

theorem keepWitness (L : Stage D I P C) (f : Ask S (n+1)) (v : Fin n → S.Old) :
    Possible (fun e => L.finds e (f.ex.force L.basis v) →
      ∃ a : S.Old, has₁ e a.val ∧ L.finds e (f.force L.basis (push v a))) := by
  have r := L.retain (A:=f.ex.force L.basis v) fun {_ _} t => f.ex.up t
  have z (p : P) : Possible (fun e : State D I => f.ex.force L.basis v p →
      ∃ a : S.Old, has₁ e a.val ∧ f.force L.basis (push v a) p) := by
    apply Possible.given
    rintro ⟨a,t⟩
    exact (Possible.haveAt₁ a.val).map fun _ u => ⟨a,u,t⟩
  apply (r.and (Possible.each z)).map
  rintro e ⟨t,g⟩ h
  obtain ⟨p,c,b,a⟩ := t h
  obtain ⟨x,d,m⟩ := g p c a
  exact ⟨x,d,p,b,m⟩

theorem calm (L : Stage D I P C) (S : Shelf C) : Possible (Calm L S) := by
  have a := Possible.each₁ fun x => Possible.each₁ fun y =>
    (L.equality x y).and (L.membership x y)
  have b := Possible.all (Size.same Nat) fun n =>
    Possible.each₁ fun f : Ask S n => vectorEvent fun v =>
      L.negative (B:=f.force L.basis v) fun {_ _} t => f.up t
  have c := Possible.all (Size.same Nat) fun n =>
    Possible.each₁ fun f : Ask S (n+1) => vectorEvent fun v => L.keepWitness f v
  apply ((shape C).and ((Possible.all (Size.same Nat) (symbols S)).and (a.and (b.and c)))).map
  rintro e ⟨h,t,k,m,v⟩
  exact ⟨h,t,fun x y f g => (k x f y g).1,fun x y f g => (k x f y g).2,
    fun {n} => m n,fun {n} => v n⟩

end Stage
end Event
end
end CountableGround
#print axioms CountableGround.Event.Stage.calm
