import FJ.SetTheory.PartitionPrinciple.Models.CountableGround.RetainedTests

/-! Evaluation retains the chosen branch indices at every node.
The dense tests for a single match or a single failure also retain
an actual index witnessing it. -/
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

def crop (e : State D I) : Name C → Name C
  | .node ι s x => node {i : ι // has e i} (fun i => s i.val)
      (fun i => crop e (x i.val))

namespace Stage
variable {e : State D I} {L : Stage D I P C} {s : ι → Option C} {x : ι → Name C}
  {t : α → Option C} {y : α → Name C} {a b : Name C}

def value (L : Stage D I P C) (e : State D I) (x : Name C) :=
  val (L.on e) (crop e x)

theorem found (L : Stage D I P C) {B : A → P → Prop}
    (m : ∀ i, rises (B i)) :
    Possible (fun e => L.finds e (fun p => ∃ i, B i p) →
      ∃ i, has e i ∧ L.finds e (B i)) := by
  apply (L.witness (B:=B)).map
  rintro e h ⟨p,k,i,v⟩
  exact h ⟨p,k,fun q t => ⟨q,Order.rfl,i,m i t v⟩⟩

variable (L : Stage D I P C) (s : ι → Option C) (t : α → Option C)
  (b : ι → α → Value P)

def matched (e : State D I) :=
  ∀ i, has e i → enabled (L.on e) (s i) →
    ∃ j, has e j ∧ enabled (L.on e) (t j) ∧ Basis.reads (L.filter e) (b i j)

theorem matchingEvent : Possible (fun e =>
    ¬L.finds e (L.basis.fault s t b) → L.matched s t b e) := by
  have f (i : ι) := L.witness (B:=fun j p => L.basis.live p (t j) ∧ (b i j).holds p)
  have z := (Possible.each (fun i => (L.guards (s i)).and (f i))).and
    (Possible.each (fun j => L.guards (t j)))
  apply ((L.tests (L.basis.fault s t b)).and z).map
  rintro e ⟨⟨p,u,h⟩,k,g⟩ no i m c
  have w := h.resolve_left fun x => no ⟨p,u,x⟩
  obtain ⟨q,v,l⟩ := (k i m).1.mp c
  obtain ⟨r,o,a,d⟩ := (L.filter e).common _ _ u v
  have dense : DenseHere r (L.basis.find t (b i)) := by
    intro z pz
    apply Classical.byContradiction
    intro bad
    exact w z (Order.trans a pz)
      ⟨i,L.basis.up (Order.trans d pz) l,fun _ m n => bad ⟨_,m,n⟩⟩
  obtain ⟨j,y,q',v',l',a'⟩ := (k i m).2 ⟨_,o,dense⟩
  exact ⟨_,y,(g j y).mpr ⟨_,v',l'⟩,_,v',a'⟩

theorem failureEvent : Possible (fun e =>
    L.matched s t b e → ¬L.finds e (L.basis.fault s t b)) := by
  have r := L.found (B:=fun i p => L.basis.live p (s i) ∧
      Basis.forbidden (L.basis.find t (b i)) p)
    (fun _ _ _ h z => ⟨L.basis.up h z.1,fun _ k => z.2 _ (Order.trans h k)⟩)
  apply (r.and ((Possible.each fun i => L.guards (s i)).and
      (Possible.each fun j => L.guards (t j)))).map
  rintro e ⟨f,u,v⟩ m h
  obtain ⟨i,x,p,g,l,bad⟩ := f h
  obtain ⟨j,y,a,k,t',w⟩ := m i x ((u _ x).mpr ⟨_,g,l⟩)
  obtain ⟨s',d,z⟩ := (v _ y).mp a
  obtain ⟨q,c,n,o⟩ := (L.filter e).common _ _ d t'
  obtain ⟨r,_,m₁,m₂⟩ := (L.filter e).common _ _ g c
  exact bad r m₁ ⟨j,L.basis.up (Order.trans n m₂) z,
    (b i j).stronger (Order.trans o m₂) w⟩

theorem half : Possible (fun e =>
    ¬L.finds e (L.basis.fault s t b) ↔ L.matched s t b e) :=
  ((L.matchingEvent s t b).and (L.failureEvent s t b)).map fun _ h => ⟨h.1,h.2⟩
end Stage
end Event
end
end CountableGround
#print axioms CountableGround.Event.Stage.half
