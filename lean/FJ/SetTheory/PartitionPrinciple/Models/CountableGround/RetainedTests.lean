import FJ.SetTheory.PartitionPrinciple.Models.CountableGround.BinaryEvents

/-! The interface needed by the truth argument. The filter meets
one given dense requirement at a retained condition. Simultaneous
tests for retained names follow from the normality rule. -/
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

structure Stage (D I P C : Type 1) [Order D] [Order P] where
  basis : Basis P C
  mark : P → C
  filter : State D I → Cone P
  on : State D I → C → Prop
  marks : ∀ e p, on e (mark p) ↔ (filter e).seen p
  guards : ∀ s, Possible (fun e => enabled (on e) s ↔ basis.readGuard (filter e) s)
  meet : ∀ E, dense E → Possible (fun e => ∃ p, has e p ∧ (filter e).seen p ∧ E p)

namespace Stage
variable {e : State D I} {L : Stage D I P C} {s : ι → Option C} {x : ι → Name C}
  {t : α → Option C} {y : α → Name C} {a b : Name C}

def finds (L : Stage D I P C) (e : State D I) (A : P → Prop) :=
  ∃ p, (L.filter e).seen p ∧ A p

theorem tests (L : Stage D I P C) (A : P → Prop) :
    Possible (fun e => Basis.tests (L.filter e) A) :=
  (L.meet (Basis.testAt A) (fun p => Basis.dense_test p A p Order.rfl)).map
    fun _ ⟨p,_,k,v⟩ => ⟨p,k,v⟩

def rises (A : P → Prop) := ∀ ⦃p q⦄, p ≤ q → A p → A q

theorem retain (L : Stage D I P C) {A : P → Prop} (m : rises A) :
    Possible (fun e => L.finds e A → ∃ p, has e p ∧ (L.filter e).seen p ∧ A p) := by
  apply (L.meet (Basis.testAt A) (fun p => Basis.dense_test p A p Order.rfl)).map
  rintro e ⟨p,l,h,k|k⟩ ⟨q,g,v⟩
  · exact ⟨p,l,h,k⟩
  obtain ⟨r,_,i,j⟩ := (L.filter e).common _ _ h g
  exact (k r i (m j v)).elim

theorem keepTest (L : Stage D I P C) {A : P → Prop} :
    Possible (fun e => (∃ p, (L.filter e).seen p ∧ DenseHere p A) →
      ∃ p, has e p ∧ (L.filter e).seen p ∧ A p) := by
  apply (L.meet (Basis.testAt A) (fun p => Basis.dense_test p A p Order.rfl)).map
  rintro e ⟨p,l,h,k|k⟩ ⟨q,g,v⟩
  · exact ⟨p,l,h,k⟩
  obtain ⟨r,_,i,j⟩ := (L.filter e).common _ _ h g
  obtain ⟨z,t,a⟩ := v _ j
  exact (k z (Order.trans i t) a).elim

theorem witness (L : Stage D I P C) {B : A → P → Prop} :
    Possible (fun e => (∃ p, (L.filter e).seen p ∧ DenseHere p (fun q => ∃ i, B i q)) →
      ∃ i, has e i ∧ L.finds e (B i)) := by
  have u (p : P) : Possible (fun e : State D I =>
      (∃ i, B i p) → ∃ i, has e i ∧ B i p) :=
    .given (fun h => .choose h)
  apply ((L.keepTest (A:=fun q => ∃ i, B i q)).and (Possible.each u)).map
  rintro e ⟨r,k⟩ g
  obtain ⟨p,d,h,l⟩ := r g
  obtain ⟨i,b,v⟩ := k _ d l
  exact ⟨i,b,_,h,v⟩

end Stage
end Event
end
end CountableGround
#print axioms CountableGround.Event.Stage.witness
