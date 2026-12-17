import FJ.SetTheory.PartitionPrinciple.Models.CountableGround.RetainedHalf

/-! The atomic truth lemma for the smaller interpretation.
Both forcing predicates are still computed on the full trees. -/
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

variable (L : Stage D I P C)
open Basis

theorem negative {B : P → Prop} (m : rises B) :
    Possible (fun e => L.finds e (forbidden B) ↔ ¬L.finds e B) := by
  apply (L.tests B).map
  intro e s
  constructor
  · rintro ⟨p,t,v⟩ ⟨q,x,h⟩
    obtain ⟨r,_,u,w⟩ := (L.filter e).common _ _ t x
    exact v _ u (m w h)
  rintro h
  obtain ⟨p,u,v⟩ := s
  exact ⟨p,u,v.resolve_left (fun x => h ⟨_,u,x⟩)⟩

theorem equality (a b : Name C) :
    Possible (fun e => reads (L.filter e) (L.basis.eq a b) ↔
      L.value e a ≈ₜ L.value e b) := by
  induction a generalizing b with
  | node ι s x ih =>
    cases b with
    | node α t y =>
      let k (i : ι) (j : α) := L.basis.eq (x i) (y j)
      let B := L.basis.mismatch s t k
      have v : rises B := fun _ _ l => L.basis.mismatch_up l
      have u := Possible.each fun i => Possible.each fun j => ih i (y j)
      apply ((L.negative v).and ((L.half s t k).and
        ((L.half t s (fun j i => k i j)).and u))).map
      rintro e ⟨no,f,g,h⟩
      constructor
      · intro yes
        have n := no.mp yes
        have l := f.mp (fun ⟨p,z,x⟩ => n ⟨p,z,.inl x⟩)
        have r := g.mp (fun ⟨p,z,x⟩ => n ⟨p,z,.inr x⟩)
        apply matching.mpr
        constructor
        · rintro ⟨⟨i,a⟩,w⟩
          obtain ⟨j,b,t',m⟩ := l _ a w
          exact ⟨⟨⟨j,b⟩,t'⟩,rfl,(h _ a _ b).mp m⟩
        rintro ⟨⟨j,b⟩,w⟩
        obtain ⟨i,a,t',m⟩ := r _ b w
        exact ⟨⟨⟨i,a⟩,t'⟩,rfl,(h _ a _ b).mp m⟩
      intro eq
      apply no.mpr
      rintro ⟨p,z,w|w⟩
      · refine f.mpr ?_ ⟨p,z,w⟩
        intro i a l
        obtain ⟨⟨⟨j,b⟩,t'⟩,_,q⟩ := (matching.mp eq).1 ⟨⟨i,a⟩,l⟩
        exact ⟨j,b,t',(h _ a _ b).mpr q⟩
      refine g.mpr ?_ ⟨p,z,w⟩
      intro j b l
      obtain ⟨⟨⟨i,a⟩,t'⟩,_,q⟩ := (matching.mp eq).2 ⟨⟨j,b⟩,l⟩
      exact ⟨i,a,t',(h _ a _ b).mpr q⟩

theorem membership (a b : Name C) :
    Possible (fun e => reads (L.filter e) (L.basis.mem a b) ↔
      Member (L.value e a) (L.value e b)) := by
  cases b with
  | node α t y =>
    have z := L.witness (B:=fun j p => L.basis.live p (t j) ∧
      (L.basis.eq a (y j)).holds p)
    apply (z.and (Possible.each fun j => (L.guards (t j)).and (L.equality a (y j)))).map
    rintro e ⟨f,h⟩
    constructor
    · intro k
      obtain ⟨j,b,p,v,l,r⟩ := f k
      exact ⟨⟨⟨j,b⟩,(h j b).1.mpr ⟨_,v,l⟩⟩,(h j b).2.mp ⟨_,v,r⟩⟩
    rintro ⟨⟨⟨j,b⟩,w⟩,q⟩
    obtain ⟨p,k,l⟩ := (h j b).1.mp w
    obtain ⟨r,d,u⟩ := (h j b).2.mpr q
    obtain ⟨s,v,m,n⟩ := (L.filter e).common _ _ k d
    exact ⟨_,v,L.basis.mem_hit j (L.basis.up m l) ((L.basis.eq ..).stronger n u)⟩

end Stage
end Event
end
end CountableGround
#print axioms CountableGround.Event.Stage.equality
#print axioms CountableGround.Event.Stage.membership
