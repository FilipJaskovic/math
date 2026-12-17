import FJ.SetTheory.PartitionPrinciple.Models.CountableGround.RetainedAtoms

/-! Restrict the indices of old names. We close under children
and unordered pairs so the ordinary quotient construction works
for every state. Under the stated closure tests this adds no
new sets, even up to a change of enumeration. -/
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

structure Used (S : Shelf C) (e : State D I) (x : Name C) : Prop where
  old : S.old x
  active : has₁ e x

structure Shape (C : Type 1) (e : State D I) : Prop where
  bit : ∀ b : DiagramForcing.Two, has e b
  fork : ∀ a b : Name C, has₁ e a → has₁ e b → has₁ e (both none a b)
  sub : ∀ {ι : Type 1} {s : ι → Option C} {x : ι → Name C},
    has₁ e (node ι s x) → ∀ i, has e i → has₁ e (x i)

theorem nodeEvent
    {T : (ι : Type 1) → (ι → Option C) → (ι → Name C) → State D I → Prop}
    (h : ∀ ι s x, Possible (T ι s x)) : Possible (fun e =>
      ∀ ι s x, has₁ e (node ι s x) → T ι s x e) := by
  let R : Name C → State D I → Prop
    | node ι s x => T ι s x
  have ok (a) : Possible (R a) := by
    cases a
    exact h _ _ _
  exact (Possible.each₁ ok).map fun _ t ι s x => t (node ι s x)

theorem shape (C : Type 1) : Possible (fun e : State D I => Shape C e) := by
  have z := Possible.each₁ fun a : Name C => Possible.each₁ fun b : Name C =>
    Possible.haveAt₁ (D:=D) (I:=I) (both none a b)
  have y := nodeEvent fun ι (_ : ι → Option C) (x : ι → Name C) =>
    Possible.each (D:=D) (I:=I) fun i => Possible.haveAt₁ (x i)
  apply (((Possible.haveAt Two.lo).and (Possible.haveAt Two.hi)).and (z.and y)).map
  rintro e ⟨⟨v,w⟩,u,h⟩
  exact ⟨fun b => by cases b; exact v; exact w,fun a b l r => u a l b r,
    fun {_ _ _} k => h _ _ _ k⟩

theorem Used.below (u : Used S e (node ι s x)) (k : Shape C e) {i : ι} (t : has e i) :
    Used S e (x i) := ⟨S.below u.old i,k.sub u.active _ t⟩

theorem Used.fork (u : Used S e a) (v : Used S e b) (k : Shape C e) :
    Used S e (both none a b) :=
  ⟨S.fork u.old v.old,k.fork _ _ u.active v.active⟩

theorem cropBoth (h : Shape C e) (a b : Name C) :
    both none (crop e a) (crop e b) ≈ₜ crop e (both none a b) := by
  apply matching.mpr
  constructor
  · rintro (_|_)
    · exact ⟨⟨Two.lo,h.bit _⟩,rfl,Eqv.refl _⟩
    exact ⟨⟨Two.hi,h.bit _⟩,rfl,Eqv.refl _⟩
  rintro ⟨(_|_),_⟩
  · exact ⟨Two.lo,rfl,Eqv.refl _⟩
  exact ⟨Two.hi,rfl,Eqv.refl _⟩

inductive Stock (S : Shelf C) (e : State D I) : Name C → Prop
  | original {a : Name C} : Used S e a → Stock S e (crop e a)
  | child {ι : Type 1} {s : ι → Option C} {x : ι → Name C} :
      Stock S e (node ι s x) → ∀ i, Stock S e (x i)
  | pair {a b : Name C} : Stock S e a → Stock S e b → Stock S e (both none a b)

def localShelf (S : Shelf C) (e : State D I) : Shelf C :=
  ⟨Stock S e,Stock.child,Stock.pair⟩

theorem source (h : Shape C e) {z : Name C} (v : Stock S e z) :
    ∃ x, Used S e x ∧ z ≈ₜ crop e x := by
  induction v with
  | original a => exact ⟨_,a,Eqv.refl _⟩
  | pair _ _ ih jh =>
    obtain ⟨a,p,k⟩ := ih
    obtain ⟨b,q,m⟩ := jh
    exact ⟨_,p.fork q h,(both_match k m).trans (cropBoth h a b)⟩
  | child _ i ih =>
    obtain ⟨a,p,k⟩ := ih
    cases a with
    | node α t y =>
      obtain ⟨⟨j,u⟩,_,v⟩ := (matching.mp k).1 i
      exact ⟨_,p.below h u,v⟩

end Stage
end Event
end
end CountableGround
#print axioms CountableGround.Event.Stage.source
#print axioms CountableGround.Event.Stage.shape
