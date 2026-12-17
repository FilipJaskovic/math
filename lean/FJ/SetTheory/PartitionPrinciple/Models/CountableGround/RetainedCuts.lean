import FJ.SetTheory.PartitionPrinciple.Models.CountableGround.RetainedTruth
import FJ.SetTheory.PartitionPrinciple.Models.Interpretation.WorldZF

/-! A retained trace does not acquire any extra elements. For a
rising predicate its elements are exactly the selected ones. -/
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


abbrev CutIndex (L : Stage D I P C) (s : ι → Option C) (T : ι → P → Prop) :=
  {r : ι × P // L.basis.live r.2 (s r.1) ∧ T r.1 r.2}

structure TraceTest (L : Stage D I P C) (s : ι → Option C)
    (T : ι → P → Prop) (e : State D I) : Prop where
  first : ∀ r : L.CutIndex s T, has e r → has e r.val.1
  guard : ∀ i, has e i → (enabled (L.on e) (s i) ↔ L.basis.readGuard (L.filter e) (s i))
  back : rising T → ∀ i, has e i → enabled (L.on e) (s i) → L.finds e (T i) →
    ∃ r : L.CutIndex s T, has e r ∧ (L.filter e).seen r.val.2 ∧ r.val.1 = i

theorem traceTest (L : Stage D I P C) (s : ι → Option C) (T : ι → P → Prop) :
    Possible (TraceTest L s T) := by
  have a := Possible.each (D:=D) (I:=I) fun r : L.CutIndex s T => Possible.haveAt r.val.1
  have b := Possible.each fun i => L.guards (s i)
  let A (i : ι) (p : P) := L.basis.live p (s i) ∧ T i p
  have c (i : ι) := Possible.each (D:=D) (I:=I) fun p =>
    Possible.given (R:= A i p) (P:=fun e =>
      ∃ r : L.CutIndex s T, has e r ∧ r.val = (i,p))
      fun t => (Possible.haveAt (⟨(i,p),t⟩ : L.CutIndex s T)).map fun _ l => ⟨_,l,rfl⟩
  have f := Possible.given fun h : rising T => Possible.each fun i =>
    (L.retain (A:=A i) fun {_ _} k w => ⟨L.basis.up k w.1,h i k w.2⟩).and (c i)
  apply (a.and (b.and f)).map
  rintro e ⟨r,g,w⟩
  refine ⟨r,g,?_⟩
  rintro h i l k ⟨q,t,z⟩
  obtain ⟨p,m,y⟩ := (g i l).mp k
  obtain ⟨u,d,j,o⟩ := (L.filter e).common _ _ m t
  obtain ⟨v,a,b,c⟩ := (w h i l).1 ⟨_,d,L.basis.up j y,h i o z⟩
  obtain ⟨r,o,d⟩ := (w h i l).2 v a c
  exact ⟨r,o,by rw [d]; exact b,by rw [d]⟩

variable {T : ι → P → Prop} {z : L.Model S e}

theorem traceEntries (h : Shape C e) (k : TraceTest L s T e)
    (u : Used S e (node ι s x)) (a : Used S e (cut L.basis L.mark s x T))
    (w : z ∈ L.showName a) :
    ∃ i, ∃ l : has e i, enabled (L.on e) (s i) ∧ L.finds e (T i) ∧
      z = L.showName (u.below h l) := by
  obtain ⟨r,l,b,y⟩ := (entries h a).mp w
  have g := (L.marks e _).mp b
  exact ⟨r.val.1,k.first r l,(k.guard _ (k.first r l)).mpr ⟨_,g,r.property.1⟩,
    ⟨_,g,r.property.2⟩,y⟩

theorem traceRead (h : Shape C e) (k : TraceTest L s T e)
    (u : Used S e (node ι s x)) (a : Used S e (cut L.basis L.mark s x T))
    (m : rising T) (U : L.Model S e → Prop)
    (f : ∀ i, ∀ l : has e i, L.finds e (T i) ↔ U (L.showName (u.below h l))) :
    z ∈ L.showName a ↔ z ∈ L.showName u ∧ U z := by
  constructor
  · intro w
    obtain ⟨i,l,b,t,rfl⟩ := traceEntries h k u a w
    exact ⟨(entries h u).mpr ⟨i,l,b,rfl⟩,(f i l).mp t⟩
  rintro ⟨w,g⟩
  obtain ⟨i,l,b,rfl⟩ := (entries h u).mp w
  obtain ⟨r,y,d,v⟩ := k.back m i l b ((f i l).mpr g)
  refine (entries h a).mpr ⟨r,y,(L.marks e _).mpr d,?_⟩
  exact (showSame ..).mpr (by change L.value e (x i) ≈ₜ L.value e (x r.val.1); rw [v])

end Stage
end Event
end
end CountableGround
#print axioms CountableGround.Event.Stage.traceRead
#print axioms CountableGround.Event.Stage.traceTest
