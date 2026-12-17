import FJ.SetTheory.PartitionPrinciple.Models.CountableGround.RetainedSeparation

/-! Retaining all traces of retained names suffices to read the
old power set. Extra traces still name subsets. -/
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


def Book (L : Stage D I P C) (S : Shelf C) (s : ι → Option C)
    (x : ι → Name C) (e : State D I) :=
  ∃ (J : Type 1) (t : J → ι → P → Prop),
    Used S e (Name.all (fun j => cut L.basis L.mark s x (t j))) ∧
    (∀ j, has e j → TraceTest L s (t j) e) ∧
    ∀ v, Used S e v → ∃ j, has e j ∧ t j = trace L.basis x v

theorem book (L : Stage D I P C) (k : S.Bounded L.basis L.mark)
    (h : S.old (node ι s x)) : Possible (L.Book S s x) := by
  obtain ⟨J,t,w,g⟩ := k h
  have a := liftName (D:=D) (I:=I) (S:=S)
    (T:=fun v e => ∃ j, has e j ∧ t j = trace L.basis x v)
    fun v y => Possible.choose (g v y)
  apply ((Possible.haveAt₁ (Name.all (fun j => cut L.basis L.mark s x (t j)))).and
    ((Possible.each fun j => L.traceTest s (t j)).and a)).map
  exact fun _ ⟨l,b,c⟩ => ⟨J,t,⟨w,l⟩,b,c⟩

theorem intersection (h : Calm L S e) (u : Used S e (node ι s x))
    (v : Used S e a) (g : Material.sub (L.showName v) (L.showName u))
    (T : ι → P → Prop) (p : T = trace L.basis x a) (w : TraceTest L s T e)
    (r : Used S e (cut L.basis L.mark s x T)) : L.showName v = L.showName r := by
  subst T
  apply Shelf.ext
  intro z
  symm
  refine (traceRead h.shape w u r (fun _ _ _ t => (L.basis.mem _ _).stronger t)
    (· ∈ L.showName v) ?_).trans (and_iff_right_of_imp (g z))
  exact fun _ b => h.mem _ _ (u.below h.shape b).active v.active

theorem powers (L : Stage D I P C) (k : S.Bounded L.basis L.mark) :
    Possible (fun e => Material.Powers (L.Model S e)) := by
  have a := liftNode (T:=fun _ => L.Book S) fun _ _ _ h => L.book k h
  apply ((L.calm S).and a).map
  rintro e ⟨h,t⟩ z
  induction z using byNodes h.shape with | g ι s x b =>
  obtain ⟨J,t,u,d,m⟩ := t _ _ _ b
  refine ⟨L.showName u,fun y => (entries h.shape u).trans ?_⟩
  constructor
  · rintro ⟨j,l,_,rfl⟩ c g
    obtain ⟨i,p,w,_,v⟩ := traceEntries h.shape (d j l) b (u.below h.shape l) g
    exact (entries h.shape b).mpr ⟨i,p,w,v⟩
  intro g
  obtain ⟨v,r,rfl⟩ := L.full h.shape y
  obtain ⟨j,l,p⟩ := m _ r
  exact ⟨j,l,trivial,intersection h b r g _ p (d j l) (u.below h.shape l)⟩

end Stage
end Event
end
end CountableGround
#print axioms CountableGround.Event.Stage.powers
