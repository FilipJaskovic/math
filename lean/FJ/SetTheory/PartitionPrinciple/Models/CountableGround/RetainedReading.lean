import FJ.SetTheory.PartitionPrinciple.Models.CountableGround.RetainedShelf

/-! Read membership and pairs on the retained names. In particular,
the quotient contains exactly their interpretations. -/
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

abbrev Model (L : Stage D I P C) (S : Shelf C) (e : State D I) :=
  (localShelf S e).World (L.on e)

def showName (L : Stage D I P C) (u : Used S e a) : L.Model S e :=
  obj (S:=localShelf S e) (L.on e) (Stock.original u)

theorem full (L : Stage D I P C) (g : Shape C e) (z : L.Model S e) :
    ∃ a : Name C, ∃ h : Used S e a, z = L.showName h := by
  induction z using byName with | m x v =>
  obtain ⟨a,h,k⟩ := source (S:=S) g v
  exact ⟨a,h,(same _ _).mpr (val_respects k)⟩

theorem showSame (u : Used S e a) (v : Used S e b) :
    L.showName u = L.showName v ↔ L.value e a ≈ₜ L.value e b := same _ _

theorem showMem (u : Used S e a) (v : Used S e b) :
    L.showName u ∈ L.showName v ↔ Member (L.value e a) (L.value e b) := Iff.rfl

theorem showRead (L : Stage D I P C) (u : Used S e a) :
    Material.Read (L.value e a) (L.showName u) :=
  Shelf.read _ _

theorem entries (h : Shape C e) (v : Used S e (node ι s x)) {z : L.Model S e} :
    z ∈ L.showName v ↔ ∃ i, ∃ k : has e i, enabled (L.on e) (s i) ∧
      z = L.showName (v.below h k) := by
  obtain ⟨a,b,rfl⟩ := L.full h z
  rw [showMem]
  constructor
  · rintro ⟨⟨⟨i,k⟩,w⟩,u⟩
    exact ⟨_,k,w,(showSame ..).mpr u⟩
  rintro ⟨i,k,w,u⟩
  exact ⟨⟨⟨_,k⟩,w⟩,(showSame ..).mp u⟩

theorem Used.pair (u : Used S e a) (v : Used S e b) (h : Shape C e) :
    Used S e (Tree.pair none a b) :=
  (u.fork u h).fork (u.fork v h) h

theorem showTwo (L : Stage D I P C) (h : Shape C e) (u : Used S e a) (v : Used S e b) :
    L.showName (u.fork v h) = two (L.showName u) (L.showName v) :=
  (same _ _).mpr (val_respects (cropBoth h a b).symm)

theorem showPair (L : Stage D I P C) (h : Shape C e) (u : Used S e a) (v : Used S e b) :
    L.showName (u.pair v h) = Material.Language.pair (L.showName u) (L.showName v) := by
  change L.showName ((u.fork u h).fork (u.fork v h) h) = _
  rw [L.showTwo h (u.fork u h) (u.fork v h),L.showTwo h u u,L.showTwo h u v]
  rfl

theorem liftName {T : Name C → State D I → Prop}
    (h : ∀ x, S.old x → Possible (T x)) :
    Possible (fun e => ∀ x, Used S e x → T x e) :=
  (Possible.each₁ fun x => Possible.given (h x)).map fun _ t x k => t x k.active k.old

theorem liftNode
    {T : (ι : Type 1) → (ι → Option C) → (ι → Name C) → State D I → Prop}
    (h : ∀ ι s x, S.old (node ι s x) → Possible (T ι s x)) : Possible (fun e =>
      ∀ ι s x, Used S e (node ι s x) → T ι s x e) :=
  (nodeEvent fun ι s x => Possible.given (h ι s x)).map
    fun _ t ι s x k => t ι s x k.active k.old

end Stage
end Event
end
end CountableGround
#print axioms CountableGround.Event.Stage.entries
#print axioms CountableGround.Event.Stage.showPair
