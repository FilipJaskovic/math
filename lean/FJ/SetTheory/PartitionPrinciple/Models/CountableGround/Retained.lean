import FJ.SetTheory.PartitionPrinciple.Models.CountableGround.Possible

/-! Indices of a node and the names they denote can live in
different types. A dependent pair gives each a token, using no
coding of one sort by another. -/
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

abbrev Bag := (T : Type 2) × T
abbrev State (D I : Type 1) [Order D] := Scene Bag D I
def key₁ (x : Z) : Bag := ⟨Z,x⟩
omit [ArraySize] in
theorem distinct₁ : Function.Injective (key₁ (Z:=Z)) := by
  intro x y h
  exact eq_of_heq (Sigma.mk.inj h).2

def key (x : A) : Bag := key₁ (ULift.up.{2} x)
omit [ArraySize] in
theorem distinct : Function.Injective (key (A:=A)) :=
  fun _ _ h => congrArg ULift.down (distinct₁ h)
def has (e : State D I) (x : A) := e.act (key x)
def has₁ (e : State D I) (x : Z) := e.act (key₁ x)
def down (c : Cone D) : Cone D where
  seen r := ∃ t, c.seen t ∧ r ≤ t
  common := by
    rintro _ _ ⟨r,s,a⟩ ⟨p,v,b⟩
    obtain ⟨t,w,x,y⟩ := c.common _ _ s v
    exact ⟨t,⟨_,w,Order.rfl⟩,Order.trans a x,Order.trans b y⟩

omit [ArraySize] in
theorem downInitial {c : Cone D} : initial (down c) :=
  fun _ _ u ⟨_,w,v⟩ => ⟨_,w,Order.trans u v⟩

omit [ArraySize] in
theorem old {c : Cone D} {r : D} (a : c.seen r) : (down c).seen r :=
  ⟨_,a,Order.rfl⟩

namespace Possible

theorem haveAt₁ (x : Z) : Possible (fun e : State D I => has₁ e x) :=
  get (Event.key₁ x)

theorem each₁ {T : Z → State D I → Prop} (h : ∀ x, Possible (T x)) :
    Possible (fun e => ∀ x, has₁ e x → T x e) :=
  key Event.key₁ distinct₁ h

theorem haveAt (x : A) : Possible (fun e : State D I => has e x) :=
  get (Event.key x)

theorem each {T : A → State D I → Prop} (h : ∀ x, Possible (T x)) :
    Possible (fun e => ∀ x, has e x → T x e) :=
  key Event.key distinct h

theorem choose {L : A → Prop} (h : ∃ x, L x) :
    Possible (fun e : State D I => ∃ x, has e x ∧ L x) := by
  obtain ⟨x,u⟩ := h
  exact (haveAt x).map fun _ v => ⟨x,v,u⟩

theorem under {B : State D I → Prop}
    {T : State D I → A → Prop} (h : Possible (fun e => ∃ x, has e x ∧ T e x))
    (k : ∀ x, Possible (fun e => T e x → B e)) : Possible B :=
  (h.and (each k)).map fun _ ⟨⟨_,u,v⟩,a⟩ => a _ u v

theorem used : Possible (fun e : Scene X D I => ∃ r, e.d.seen r) :=
  Early.fixed fun _ _ _ => Late.nonempty

open Closure (Can)
theorem diagram {E : D → Prop} (h : dense E) :
    Possible (fun e : Scene X D I => ∃ r, e.d.seen r ∧ E r) := by
  have a : Early (fun u : Folder X D I → Prop => denseOn (scope u) E) := by
    apply Early.key (place (X:=X) (I:=I)) placeInj
    intro r
    obtain ⟨t,l,k⟩ := h r
    exact (Early.get (place t : Folder X D I)).usingRule fun _ v => ⟨_,l,v,k⟩
  exact a.usingRule fun _ v _ _ => Late.hit v

theorem seen {T : D → Scene X D I → Prop} (h : ∀ r, Possible (T r)) :
    Possible (fun e => ∀ r, e.d.seen r → T r e) := by
  exact (Early.key (place (X:=X) (I:=I)) placeInj (fun i => h i)).usingRule
    fun _ t F k => Late.seen (fun i b => t i b F k)

theorem keeps :
    Possible (fun e : State D I => ∀ r, e.d.seen r → has e r) :=
  seen (fun _ => haveAt _)
end Possible

end Event
end
end CountableGround
#print axioms CountableGround.Event.Possible.each
#print axioms CountableGround.Event.Possible.keeps
