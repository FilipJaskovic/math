import FJ.SetTheory.PartitionPrinciple.Models.CountableGround.RetainedCuts

/-! Separation by a formula of the retained world. -/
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


theorem unaryRead (h : Calm L S e) {p : L.Model S e → Prop}
    (q : Material.Formula Material.current p) :
    ∃ f : Ask S 1, has₁ e f ∧ ∀ a, ∀ u : Used S e a,
      (L.finds e (f.force L.basis (fun _ => ⟨a,u.old⟩)) ↔ p (L.showName u)) := by
  obtain ⟨t,g⟩ := unary q
  obtain ⟨f,l,b⟩ := formula h t
  refine ⟨f,l,?_⟩
  intro a u
  exact (b (fun _ => ⟨a,u.old⟩) (fun _ => u.active)).trans (g (L.showName u)).symm

theorem binaryRead (h : Calm L S e) {p : L.Model S e → L.Model S e → Prop}
    (q : Material.Binary p) :
    ∃ f : Ask S 2, has₁ e f ∧ ∀ a b, ∀ u : Used S e a, ∀ v : Used S e b,
      (L.finds e (f.force L.basis (twoArgs ⟨a,u.old⟩ ⟨b,v.old⟩)) ↔
        p (L.showName u) (L.showName v)) := by
  obtain ⟨t,g⟩ := binary q
  obtain ⟨f,l,d⟩ := formula h t
  refine ⟨f,l,?_⟩
  intro a b u v
  have c : selected e (S:=S) (fun _ : Fin 1 => ⟨a,u.old⟩) := fun _ => u.active
  have z := d _ (c.push (a:=⟨b,v.old⟩) v.active)
  rw [L.presentPush c v] at z
  exact z.trans (g (L.showName u) (L.showName v)).symm

theorem byNodes (h : Shape C e) {T : L.Model S e → Prop}
    (g : ∀ ι s x, ∀ u : Used S e (node ι s x), T (L.showName u)) (z : L.Model S e) :
    T z := by
  obtain ⟨a,u,rfl⟩ := L.full h z
  cases a
  exact g _ _ _ u

def Separators (L : Stage D I P C) (S : Shelf C) (s : ι → Option C)
    (x : ι → Name C) (e : State D I) :=
  ∀ u : Used S e (node ι s x), ∀ f : Ask S 1, has₁ e f →
    Used S e (cut L.basis L.mark s x (onBranch L.basis u.old f)) ∧
      TraceTest L s (onBranch L.basis u.old f) e

theorem separates (L : Stage D I P C) (k : S.Selections L.basis L.mark) :
    Possible (fun e => Material.Separates (L.Model S e)) := by
  have a (ι : Type 1) (s : ι → Option C) (x : ι → Name C) (h : S.old (node ι s x)) :
      Possible (Separators L S s x) := by
    have t := Possible.each₁ fun f : Ask S 1 =>
      (Possible.haveAt₁ (cut L.basis L.mark s x (onBranch L.basis h f))).and
        (L.traceTest s (onBranch L.basis h f))
    exact t.map fun _ r _ f b => ⟨⟨k h f,(r f b).1⟩,(r f b).2⟩
  apply ((L.calm S).and (liftNode (T:=fun _ => Separators L S) a)).map
  rintro e ⟨h,t⟩ p q
  obtain ⟨f,l,g⟩ := unaryRead h q
  intro z
  induction z using byNodes h.shape with | g ι s x u =>
  obtain ⟨v,w⟩ := t ι s x u u f l
  exact ⟨L.showName v,fun _ => traceRead h.shape w u v (fun _ _ _ b => f.up b) p
    (fun _ m => g _ (u.below h.shape m))⟩

end Stage
end Event
end
end CountableGround
#print axioms CountableGround.Event.Stage.separates
