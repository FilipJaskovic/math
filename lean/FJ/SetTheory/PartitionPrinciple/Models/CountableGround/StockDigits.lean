import FJ.SetTheory.PartitionPrinciple.Models.CountableGround.StockReading

/-! Encode ground tags by von Neumann ordinals. In the smaller
interpretation some predecessors may be absent, but equality of
two retained tags still implies equality of their original indices. -/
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


open Zermelo (earlier)
def ordinalStep (x : A) (t : ∀ y, earlier y x → Pure) : Pure :=
  node {y // earlier y x} (fun _ => PUnit.unit) (fun i => t i.val i.property)
def ordinal (x : A) : Pure :=
  Zermelo.wf.fix ordinalStep x

omit [ArraySize] in
theorem ordinal_eq (x : A) :
    ordinal x = node {y // earlier y x} (fun _ => PUnit.unit) (fun i => ordinal i.val) := by
  unfold ordinal
  rw [WellFounded.fix_eq]
  rfl

def digit (x : A) : Name C := constant (ordinal x)
omit [ArraySize] in
theorem digit_eq (x : A) :
    digit (C:=C) x =
      Name.all (fun i : {y // earlier y x} => digit i.val) := by
  unfold digit
  rw [ordinal_eq x]
  rfl

structure Digits (C A : Type 1) (e : State D I) : Prop where
  active : ∀ i : A, has e i → has₁ e (digit (C:=C) i)
  before : ∀ i : A, has e i → restricts e (fun j => earlier j i)

theorem digitTest (C A : Type 1) : Possible (fun e : State D I => Digits C A e) := by
  apply (Possible.each fun i : A => (Possible.haveAt₁ (digit (C:=C) i)).and
    (restrictTest (fun j => earlier j i))).map
  exact fun _ u => ⟨fun i k => (u i k).1,fun i k => (u i k).2⟩

namespace Reader
variable (h : Reader L S e) {i j : A}

def num (i : A) := h.see (digit i)
include h in
theorem tag (v : Digits C A e) (z : has e i) : Used S e (digit i) :=
  ⟨h.constants _,v.active i z⟩

theorem lt (v : Digits C A e) (b : has e j) (a : has e i)
    (u : earlier i j) : h.num i ∈ h.num j := by
  have k := h.tag v b
  unfold num
  rw [digit_eq j] at k ⊢
  exact (h.list k _).mpr ⟨⟨i,u⟩,(v.before _ b _ u).mpr a,rfl⟩

theorem num_inj (v : Digits C A e) (a : has e i) (b : has e j)
    (t : h.num i = h.num j) : i = j := by
  rcases Zermelo.line i j with g|g|g
  · have w := h.lt v b a g
    rw [t] at w
    exact (noLoop _ w).elim
  · exact g
  have w := h.lt v a b g
  rw [t] at w
  exact (noLoop _ w).elim

end Reader

end Stage
end Event
end
end CountableGround
#print axioms CountableGround.Event.Stage.Reader.num_inj
