import FJ.SetTheory.PartitionPrinciple.Forcing.LocalClasses.FrozenReversal
import FJ.SetTheory.PartitionPrinciple.Forcing.LocalClasses.LabelInterpretation

/-!
Relate the two comparisons after the second forcing, using only the
old index and placement sets and the frozen relations on them. This
step does not use countable closure, cardinal arithmetic, or choice.
-/
namespace LocalClasses
open LiftedProbe (Order)
open LiftedProbe.Order (trans)
open DiagramSelection DiagramForcing
noncomputable section

variable {D I W Z : Type 1} [Order D]

variable {T M : Type 1} [Order T]

open Tokens

/-- The second comparison uses a stronger support. Forgetting that
support maps each of its placements to one for the first comparison. -/
structure FibreLink (back : T → D) (has : T → I → Prop)
    (P O : D → I → Prop) (P' F : T → I → Prop) : Prop where
  before : ∀ s i, P' s i → P (back s) i
  after : ∀ r s i, P r i → has s i → P' s i
  apart : ∀ r t i, P r i → ¬O t i
  additional : ∀ t i, F t i → O (back t) i

variable {back : T → D} {has : T → I → Prop}
  {P O : D → I → Prop} {P' F : T → I → Prop}
  {d : Cone D} {e : Cone T}

theorem FibreLink.receive (k : FibreLink back has P O P' F)
    (along : ∀ s, e.seen s → d.seen (back s))
    (cover : ∀ i, ∃ s, e.seen s ∧ has s i) {a : T → I → I → Prop}
    (h : Checked (simple P') (simple F) a) :
    Assemble.Injects (unionAt d P) (unionAt d O) (rowsAt e a) := by
  have old : unionAt e P' = unionAt d P := by
    funext i
    apply propext
    constructor
    · rintro ⟨s,z,v⟩
      exact ⟨_,along _ z,k.before _ _ v⟩
    rintro ⟨r,_,v⟩
    obtain ⟨s,z,u⟩ := cover i
    exact ⟨s,z,k.after _ _ _ v u⟩
  have f := unionGraph e h
  rw [old] at f
  refine { f with within := ?_ }
  intro _ _ h
  obtain ⟨s,z,u⟩ := f.within h
  exact ⟨_,along _ z,k.additional _ _ u⟩

namespace Language

variable (L : Language D I W) {small : I → Prop} {c : Four D I W}
   {a : T → I → I → Prop} (pick : Test.Pick M)
   (code : ∀ i, small i → M) (distinct : ∀ i j h k, code i h = code j k → i = j)
   (l : FibreLink back has P O P' F)
   (main : L.casesAt small P O c) (other : Checked (simple P') (simple F) a)
   (along : ∀ s, e.seen s → d.seen (back s))
   (cover : ∀ i, ∃ s, e.seen s ∧ has s i) (generic : L.meets d)

include pick code distinct l main other along cover generic in
theorem compare :
    ∃ j, Assemble.Injects (L.quotient d) (L.set d) j := by
  refine L.reverseAt pick code distinct generic main ?_ (l.receive along cover other)
  rintro i ⟨s,_,v⟩ ⟨r,_,u⟩
  exact l.apart _ _ _ u v

open Assemble

include pick code distinct l main other along cover generic in
theorem onLabels {A B : Type 1} (label : I → A) (b : B → A)
    (lh : Function.Injective label) (bh : Function.Injective b)
    (covers : ∀ z, ∃ i, label i = b z)
    (X : B → Prop) (R : B → B → Prop)
    (dom : ∀ i, L.set d i ↔ ∃ z, X z ∧ label i = b z)
    (rel : ∀ i z, L.set d i → label i = b z →
      ∀ j, L.contains d (L.row i) j ↔ ∃ t, R z t ∧ label j = b t)
    (mem : ∀ z t, R z t → X t) :
    ∃ j, Injects (image X R) X (interpreted (relation label b) j) := by
  obtain ⟨j,u⟩ := L.compare pick code distinct l main other along cover generic
  exact ⟨j,interpretedInjection (relation label b)
    (readsRows label b lh bh covers (r:=fun i => L.contains d (L.row i)) dom rel)
    (relation.single label b bh) mem u⟩

end Language
end
end LocalClasses
open LocalClasses
#print axioms FibreLink.receive
#print axioms Language.onLabels
