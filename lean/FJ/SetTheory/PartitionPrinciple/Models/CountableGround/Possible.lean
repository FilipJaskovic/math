import FJ.SetTheory.PartitionPrinciple.Models.CountableGround.EarlyShort

/-! A single condition on the two stages. First close the stock
of possible parameters and meet its binary tests. Only then choose
a countable substock and a cone for the tests of the second stage. -/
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

abbrev Folder (X : Type u) (D I : Type 1) := File (X ⊕ D) I
def entry (x : X) : Folder X D I := .inl (.inl x)
def place (r : D) : Folder X D I := .inl (.inr r)
def saved (u : Folder X D I → Prop) (x : X) := u (entry x)
def scope (u : Folder X D I → Prop) (r : D) := u (place r)

omit [Order D] in
theorem entryInj : Function.Injective (entry (X:=X) (D:=D) (I:=I)) :=
  fun _ _ e => Sum.inl.inj (Sum.inl.inj e)

omit [Order D] in
theorem placeInj : Function.Injective (place (X:=X) (D:=D) (I:=I)) :=
  fun _ _ e => Sum.inr.inj (Sum.inl.inj e)

structure Scene (X : Type u) (D I : Type 1) [Order D] where
  act : X → Prop
  F : Sheet I
  d : Cone D

open Closure (Can)

def Possible (P : Scene X D I → Prop) :=
  Early (fun u : Folder X D I → Prop =>
    ∀ F, attends u F → Late (scope u) (saved u) (fun a d => P ⟨a,F,d⟩))

namespace Possible
variable {P Q : Scene X D I → Prop}

theorem map (h : Possible P) (f : ∀ e, P e → Q e) : Possible Q :=
  h.usingRule fun _ t F k => (t F k).map (fun a d => f ⟨a,F,d⟩)

theorem fixed (h : ∀ e, P e) : Possible P :=
  Early.fixed fun _ F _ => Late.fixed fun a d => h ⟨a,F,d⟩

theorem given {R : Prop} (h : R → Possible P) : Possible (fun e => R → P e) := by
  by_cases r : R
  · exact (h r).map fun _ g _ => g
  exact fixed fun _ w => (r w).elim

theorem and (h : Possible P) (g : Possible Q) : Possible (fun e => P e ∧ Q e) := by
  exact (Early.and h g).usingRule fun _ t F k => (t.1 F k).and (t.2 F k)

theorem get (x : X) : Possible (fun e : Scene X D I => e.act x) := by
  exact (Early.get (entry x : Folder X D I)).usingRule fun _ h _ _ => Late.get h

theorem all {A : Type _} {T : A → Scene X D I → Prop} (b : Size Nat A) (h : ∀ i, Possible (T i)) :
    Possible (fun e => ∀ i, T i e) := by
  exact (Early.all b (fun i => h i)).usingRule
    fun _ t F k => Late.all b (fun i => t i F k)

theorem one {T : X → Scene X D I → Prop} (h : ∀ x, Possible (T x)) :
    Possible (fun e => ∀ x, e.act x → T x e) := by
  have g := Early.key (entry : X → Folder X D I) entryInj (fun x => h x)
  exact g.usingRule fun _ t F k => Late.one (fun x a => t x a F k)

theorem key {T : Y → Scene X D I → Prop} (f : Y → X) (inj : Function.Injective f)
    (h : ∀ y, Possible (T y)) :
    Possible (fun e => ∀ y, e.act (f y) → T y e) := by
  have u (x : X) : Possible (fun e => ∀ y, f y = x → T y e) := by
    by_cases b : ∃ y, f y = x
    · obtain ⟨i,rfl⟩ := b
      exact (h i).map fun _ k j e => (inj e).symm ▸ k
    exact fixed fun _ y h => (b ⟨_,h⟩).elim
  exact (one u).map fun _ a v k => a _ k v rfl

/-- Sample below a prescribed product condition. -/
theorem through (c : Bits I ArraySize.K) (r : D) (h : Possible P) :
    ∃ e : Scene X D I, Bound Nat (Subtype e.act) ∧ c.Read e.F ∧ e.d.seen r ∧ P e := by
  have g := Early.get (place r : Folder X D I)
  obtain ⟨_,F,⟨t,k⟩,l,v⟩ := (Early.and h g).sample c
  obtain ⟨a,d,w,m,e⟩ := (t F v).sample (r:=r) k
  exact ⟨⟨a,F,d⟩,w,l,m,e⟩

theorem sample (r : D) (h : Possible P) :
    ∃ e : Scene X D I, Bound Nat (Subtype e.act) ∧ P e := by
  obtain ⟨e,w,_,_,a⟩ := through (ProductName.emptyBits I ArraySize.K) r h
  exact ⟨e,w,a⟩

end Possible
end Event
end
end CountableGround
#print axioms CountableGround.Event.Possible.sample
#print axioms CountableGround.Event.Possible.one
