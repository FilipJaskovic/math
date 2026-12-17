import FJ.SetTheory.PartitionPrinciple.Diagrams.Construction.Inclusions

/-! A direct substitute for reordering the presentation. Compare two
submonoids C ⊆ D of the current stage. If x is in D and xy in C,
require y in C. All quantifiers refer to elements of the ambient monoid.
At a single omitted operation this uses D equal to the whole extension.
At later stages the two submonoids have the same selected generators. -/
namespace HorizontalSuffix
open LiftedProbe HorizontalProbe HorizontalWords
open Order (trans)
open Monoid (assoc oneMul mulOne cancel leIff)
noncomputable section

variable {T U V : Type 1} [Monoid T] [Monoid U] [Monoid V]

structure Part (T : Type 1) [Monoid T] where
  mem : T → Prop
  unit : mem 1
  mul : ∀ {x y}, mem x → mem y → mem (x*y)

def Closed (C D : Part T) :=
  ∀ {x y}, D.mem x → C.mem (x*y) → C.mem y

structure Pair (C D : Part T) : Prop where
  incl : ∀ {x}, C.mem x → D.mem x
  right : Closed C D

namespace Part
variable {C D : Part T}

def total (T : Type 1) [Monoid T] : Part T :=
  ⟨fun _ => True,trivial,fun _ _ => trivial⟩

theorem relative (k : Pair C D) : Closed C C := fun x h => k.right (k.incl x) h

/-- A set of left generators, together with any previous elements. -/
inductive Words (s : T → Prop) : T → Prop
  | one : Words s 1
  | letter {x} : s x → Words s x
  | product {x y} : Words s x → Words s y → Words s (x*y)

def span (s : T → Prop) : Part T := ⟨Words s,Words.one,Words.product⟩

theorem left {C : Part T} {s : T → Prop}
    (g : ∀ {x y}, s x → C.mem (x*y) → C.mem y) : Closed C (span s) := by
  intro x y h
  change Words s x at h
  induction h generalizing y with
  | one => rw [oneMul]; exact id
  | letter t => exact g t
  | product u v a b =>
    intro k
    rw [assoc] at k
    exact b (a k)

theorem included {s : T → Prop} (k : ∀ {x}, s x → C.mem x) :
    ∀ {x}, (span s).mem x → C.mem x := by
  intro x h
  change Words s x at h
  induction h with
  | one => exact C.unit
  | letter h => exact k h
  | product _ _ h l => exact C.mul h l

def add (C : Part T) (e : T → U) (fresh : U → Prop) : Part U :=
  span (fun x => (∃ y, C.mem y ∧ x = e y) ∨ fresh x)

theorem old {e : T → U} {s : U → Prop} {x} (h : C.mem x) : (C.add e s).mem (e x) :=
  Words.letter (Or.inl ⟨_,h,rfl⟩)

theorem new {e : T → U} {s : U → Prop} {x} (h : s x) : (C.add e s).mem x :=
  Words.letter (Or.inr h)

theorem monotone (a : Pair C D) (e : T → U) (s : U → Prop) :
    ∀ {x}, (C.add e s).mem x → (D.add e s).mem x := by
  apply included
  rintro _ (⟨x,h,rfl⟩|g)
  · exact old (a.incl h)
  exact new g

end Part

structure Inclusion (T U : Type 1) [Monoid T] [Monoid U] where
  emb : DiagramStage.EmbedOrder T U
  unit : emb.run 1 = 1
  product : ∀ x y, emb.run (x*y) = emb.run x * emb.run y

namespace Inclusion
variable (e : Inclusion T U)
abbrev run := e.emb.run

def send (C : Part T) : Part U where
  mem x := ∃ y, C.mem y ∧ x = e.run y
  unit := ⟨_,C.unit,e.unit.symm⟩
  mul := by
    rintro _ _ ⟨x,h,rfl⟩ ⟨y,k,rfl⟩
    exact ⟨_,C.mul h k,(e.product _ _).symm⟩

theorem reflects {C : Part T} {x} : (e.send C).mem (e.run x) ↔ C.mem x :=
  ⟨by rintro ⟨y,h,k⟩; exact (e.emb.inj k).symm ▸ h,fun h => ⟨_,h,rfl⟩⟩

theorem suffix {x y : T} {z : U} (p : e.run x * z = e.run y) :
    ∃ t, y = x*t ∧ z = e.run t := by
  obtain ⟨t,h⟩ := leIff.mp (e.emb.cmp.mp (leIff.mpr ⟨_,p.symm⟩))
  exact ⟨t,h,cancel (p.trans ((congrArg _ h).trans (e.product _ _)))⟩

theorem skipped {C D : Part T} (a : Pair C D) : Pair (e.send C) (e.send D) := by
  constructor
  · rintro _ ⟨_,h,rfl⟩; exact ⟨_,a.incl h,rfl⟩
  rintro _ _ ⟨x,h,rfl⟩ ⟨y,k,t⟩
  obtain ⟨z,rfl,rfl⟩ := e.suffix t
  exact ⟨z,a.right h k,rfl⟩

end Inclusion
end
end HorizontalSuffix

#print axioms HorizontalSuffix.Inclusion.skipped
