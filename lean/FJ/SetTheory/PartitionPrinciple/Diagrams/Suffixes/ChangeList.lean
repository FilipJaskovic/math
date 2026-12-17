import FJ.SetTheory.PartitionPrinciple.Diagrams.Suffixes.Changes
import FJ.SetTheory.PartitionPrinciple.Diagrams.Suffixes.MergerSuffix
import FJ.SetTheory.PartitionPrinciple.Diagrams.Suffixes.ProbeSuffix

/-! Both extensions satisfy the right-factor requirements for a change.
Only the start positions of prescribed overlaps, the boundary data and
the right quotients along a path must be included as parameters. -/
namespace HorizontalSuffix
open LiftedProbe HorizontalProbe HorizontalWords
open Order (trans)
open Monoid (assoc oneMul mulOne cancel leIff)
noncomputable section

variable {T U V : Type 1} [Monoid T] [Monoid U] [Monoid V]


namespace Merger
open MergerWords
variable {I : Type 1} [Joins T] (L : Prescription I T)

omit [Joins T] in
theorem localList (i j : I) :
    ∃ s : T → Prop, Thin s ∧ ∀ x y, L.atPoint i x = L.atPoint j y →
      ∃ a b v, s a ∧ s b ∧ x = a*v ∧ y = b*v := by
  by_cases h : ∃ x y, L.atPoint i x = L.atPoint j y
  · obtain ⟨x,y,q⟩ := h
    obtain ⟨a,b,k⟩ := L.meet (L.equal.mp q)
    refine ⟨_,(Thin.single a).union (Thin.single b),?_⟩
    intro x y r
    obtain ⟨v,a',b'⟩ := (k _ _).mp (L.equal.mp r)
    exact ⟨a,b,v,Or.inl rfl,Or.inr rfl,a',b'⟩
  exact ⟨_,Thin.single 1,fun x y k => (h ⟨x,y,k⟩).elim⟩

omit [Joins T] in
theorem list (c : Thin (fun _ : I => True)) :
    ∃ s : T → Prop, Thin s ∧ ∀ C : Part T, (∀ x, s x → C.mem x) → Parameters L C := by
  let r := fun i j => Classical.choose (localList L i j)
  have h := fun i j => Classical.choose_spec (localList L i j)
  let s := fun x => ∃ i, True ∧ ∃ j, True ∧ r i j x
  have a : Thin s := c.fibers (fun i _ => c.fibers (fun j _ => (h i j).1))
  refine ⟨s,a,?_⟩
  intro C k i j x y p
  obtain ⟨a,b,v,u,w,q⟩ := (h i j).2 x y p
  exact ⟨a,b,v,k _ ⟨i,trivial,j,trivial,u⟩,k _ ⟨i,trivial,j,trivial,w⟩,q⟩

def change (c : Thin (fun _ : I => True)) : Change T (Word T L.Space) where
  inc := embed L
  gen := generator L
  params := Classical.choose (list L c)
  small := (c.image L.first).shrink (by rintro _ ⟨i,rfl⟩; exact ⟨i,trivial,rfl⟩)
  count := (Classical.choose_spec (list L c)).1
  covers := all (L:=L)
  birth := atBirth L
  selected := fun {_ _} h k => selected h ((Classical.choose_spec (list L c)).2 _ k)

end Merger

namespace Probe
variable [Joins T] (A : Path T)

def params (x : T) := x = A.b ∨ x = A.e ∨ (∃ i, x = A.finish i) ∨
    ∃ i j, ∃ h : i ≤ j, x = A.along h

omit [Joins T] in
theorem list : Thin (params A) := by
  apply (Thin.single _).union
  apply (Thin.single _).union
  apply Thin.union
  · exact Thin.seq (fun i => Thin.single _)
  apply Thin.seq
  intro i
  apply Thin.seq
  intro j
  by_cases h : i ≤ j
  · exact (Thin.single (A.along h)).shrink (fun _ ⟨_,k⟩ => k)
  exact ⟨fun _ => none,fun _ ⟨p,_⟩ => (h p).elim⟩

def change : Change T A.Carrier where
  inc := embed A
  gen := generator A
  params := params A
  small := Thin.seq (fun i => Thin.single _)
  count := list A
  covers := all A
  birth := atBirth A
  selected := by
    intro C D h k
    exact selected h ⟨k _ (Or.inl rfl),k _ (Or.inr (Or.inl rfl)),
      fun {i j} p => k _ (Or.inr (Or.inr (Or.inr ⟨i,j,p,rfl⟩))),
      fun i => k _ (Or.inr (Or.inr (Or.inl ⟨i,rfl⟩)))⟩

end Probe
end
end HorizontalSuffix
#print axioms HorizontalSuffix.Merger.change
#print axioms HorizontalSuffix.Probe.change
