import FJ.SetTheory.PartitionPrinciple.Forcing.LocalClasses.PowerValues
import FJ.SetTheory.PartitionPrinciple.Forcing.Ground.NoMap

/-! On actual labels, the parent graph is a surjection. Any injection
of its tagged sum into the sum of the constant family would give a
specific injection of the children into the parents. This calculation
does not place any restriction on changes of the tag. -/

namespace Assemble

open LocalClasses.Visible
variable {A I : Type 1}

structure OntoRows (B H : A → Prop) (E : A → A → Prop) : Prop where
  functions : single E
  domain : ∀ z, dom E z ↔ B z
  range : ∀ y, ran E y ↔ H y

/-- The row over y consists of those z with E z y. -/
def taggedRows (H : A → Prop) (E : A → A → Prop) (p : A × A) := H p.1 ∧ E p.2 p.1

def mark (E : A → A → Prop) (z : A) (p : A × A) := E z p.1 ∧ p.2 = z

variable {B H : A → Prop} {E : A → A → Prop} (parent : OntoRows B H E)

include parent in
theorem mark_inj : Injects B (taggedRows H E) (mark E) := by
  constructor
  · intro z
    constructor
    · intro h
      obtain ⟨y,t⟩ := (parent.domain z).mpr h
      exact ⟨(y,z),t,rfl⟩
    rintro ⟨p,a,_⟩
    exact (parent.domain z).mp ⟨p.1,a⟩
  · rintro z ⟨y,b⟩ ⟨h,l⟩
    change b = z at l
    exact ⟨(parent.range _).mp ⟨z,h⟩,l.symm ▸ h⟩
  · rintro z p q ⟨h,t⟩ ⟨k,w⟩
    exact Prod.ext (parent.functions h k) (t.trans w.symm)
  rintro z b p ⟨_,t⟩ ⟨_,w⟩
  exact t.symm.trans w

include parent in
theorem comparison {j : A × A → A × A → Prop} {k : A × A → A → Prop}
    (sumMap : Injects (taggedRows H E) (both A H) j) (square : Injects (both A H) H k) :
    Injects B H (compose (compose (mark E) j) k) :=
  ((mark_inj parent).comp sumMap).comp square

end Assemble


namespace LocalClasses
open LiftedProbe (Order)
open LiftedProbe.Order (trans)
open DiagramSelection DiagramForcing
noncomputable section

variable {D I W Z : Type 1} [Order D]

open Assemble
namespace Visible

variable {A : Type 1} (d : Cone D) (f : I → A) (fi : Function.Injective f)
  (edges : D → I → I → Prop) (B H : I → Prop)

include fi in
theorem liftOnto (onto : OntoRows B H (fun i j => ∃ r, d.seen r ∧ edges r i j)) :
    OntoRows (image B f) (image H f) (child d f edges) := by
  constructor
  · rintro _ _ _ ⟨r,i,j,v,h,rfl,rfl⟩ ⟨s,k,l,w,t,b,rfl⟩
    have y := fi b
    subst k
    exact congrArg f (onto.functions ⟨r,v,h⟩ ⟨s,w,t⟩)
  · intro z
    constructor
    · rintro ⟨_,r,i,j,v,h,rfl,rfl⟩
      exact ⟨i,(onto.domain i).mp ⟨j,r,v,h⟩,rfl⟩
    rintro ⟨i,k,rfl⟩
    obtain ⟨j,r,v,h⟩ := (onto.domain i).mpr k
    exact ⟨_,r,i,j,v,h,rfl,rfl⟩
  intro z
  constructor
  · rintro ⟨_,r,i,j,v,h,rfl,rfl⟩
    exact ⟨j,(onto.range j).mp ⟨i,r,v,h⟩,rfl⟩
  rintro ⟨j,k,rfl⟩
  obtain ⟨i,r,v,h⟩ := (onto.range j).mpr k
  exact ⟨_,r,i,j,v,h,rfl,rfl⟩

end Visible
end
end LocalClasses

namespace DiagramForcing
open LiftedProbe (Order Join leOfEq)
open LiftedProbe.Order (trans)
open HorizontalProbe (Monoid)
open DiagramStage (System)
open DiagramStage.System (endpt root source fits)
open DiagramSelection
noncomputable section

variable {T P G I : Type 1} [Monoid T] [Order P] [Mul P] [System P T]
open LocalClasses
open Ground (Above)
open Point
variable {kind : I → Bool} {q p t : Tile P T I kind} {K L κ : Type 1} {α β E : P}
open Assemble Visible

namespace Ground

theorem parentsOnto {A : Type 1} (d : Cone (Above q))
    (f : I → A) (fi : Function.Injective f)
    (cover : ∀ i, ∃ r, d.seen r ∧ r.val.Full ∧ r.val.contains i) :
    OntoRows (image (fun i => kind i = false) f) (image (fun i => kind i = true) f)
      (child d f (fun r i j => r.val.Edge i j)) := by
  have cov : ∀ i, ∃ r, d.seen r ∧ r.val.contains i := by
    intro i
    obtain ⟨r,h,_,v⟩ := cover i
    exact ⟨r,h,v⟩
  obtain ⟨m,n⟩ := assignment cov
  exact liftOnto d f fi _ _ _ ⟨m,n,fun _ => assignedRange cover⟩

end Ground
end
end DiagramForcing
#print axioms Assemble.comparison
#print axioms DiagramForcing.Ground.parentsOnto
