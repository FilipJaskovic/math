import FJ.SetTheory.PartitionPrinciple.Models.CountableGround.RetainedSeparation

/-! For each retained branch it suffices to find an active condition
and use the stock witness supplied there. -/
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


def Store (L : Stage D I P C) (S : Shelf C) (s : ι → Option C)
    (x : ι → Name C) (f : Ask S 2) (e : State D I) :=
  ∀ h : S.old (node ι s x), ∃ (J : Type 1) (u : J → S.Old),
    Used S e (Name.all (fun j => (u j).val)) ∧ ∀ i, has e i →
    L.finds e (f.ex.force L.basis (fun _ => ⟨x i,S.below h i⟩)) →
      ∃ j, has e j ∧ L.finds e (f.force L.basis (twoArgs ⟨x i,S.below h i⟩ (u j)))

theorem stores (L : Stage D I P C) (k : S.Supply L.basis) (h : S.old (node ι s x))
    (f : Ask S 2) : Possible (L.Store S s x f) := by
  obtain ⟨J,u,v,t⟩ := k h f
  let A (i : ι) := f.ex.force L.basis (fun _ => ⟨x i,S.below h i⟩)
  have b (i : ι) := (L.retain (A:=A i) fun {_ _} r => f.ex.up r).and
    (Possible.each fun p => Possible.given fun y : A i p => Possible.choose (t i p y))
  apply ((Possible.haveAt₁ (Name.all (fun j => (u j).val))).and (Possible.each b)).map
  rintro e ⟨l,a⟩ _
  refine ⟨J,u,⟨v,l⟩,?_⟩
  intro i m g
  obtain ⟨p,c,w,r⟩ := (a _ m).1 g
  obtain ⟨j,y,o⟩ := (a _ m).2 _ c r
  exact ⟨j,y,_,w,o⟩

theorem collects (L : Stage D I P C) (k : S.Supply L.basis) :
    Possible (fun e => Material.Collects (L.Model S e)) := by
  have a := liftNode (S:=S)
    (T:=fun _ s x e => ∀ f : Ask S 2, has₁ e f → L.Store S s x f e)
    fun _ _ _ h => Possible.each₁ fun f => L.stores k h f
  apply ((L.calm S).and a).map
  rintro e ⟨h,t⟩ p q z
  obtain ⟨f,l,g⟩ := binaryRead h q
  induction z using byNodes h.shape with | g ι s x b =>
  obtain ⟨J,u,v,d⟩ := t _ _ _ b f l b.old
  refine ⟨L.showName v,?_⟩
  rintro y m ⟨c,r⟩
  obtain ⟨i,w,_,rfl⟩ := (entries h.shape b).mp m
  obtain ⟨a,k,rfl⟩ := L.full h.shape c
  obtain ⟨p,z,o⟩ := (g _ _ (b.below h.shape w) k).mpr r
  obtain ⟨j,y,f⟩ := d _ w ⟨p,z,⟨a,k.old⟩,o⟩
  exact ⟨L.showName (v.below h.shape y),(entries h.shape v).mpr ⟨j,y,trivial,rfl⟩,
    (g _ _ (b.below h.shape w) (v.below h.shape y)).mp f⟩

end Stage
end Event
end
end CountableGround
#print axioms CountableGround.Event.Stage.collects
