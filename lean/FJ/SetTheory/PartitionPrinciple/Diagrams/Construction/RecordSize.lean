import FJ.SetTheory.PartitionPrinciple.Diagrams.Construction.Addresses
import FJ.SetTheory.PartitionPrinciple.Forcing.RecordTransport
import FJ.SetTheory.PartitionPrinciple.Forcing.LocalClasses.OrdinalCodes

/-!
Bound every raw record by the same ordinal. Least choices are
determined by the ground wellorder even for new sets of candidates.
-/
namespace DiagramStage
open LiftedProbe HorizontalProbe HorizontalWords
open Order (trans)
open DiagramStage.System (endpt root fits)
noncomputable section

namespace Construction
open HorizontalSuffix
variable {I : Type 1} [Index I] [Capacity I] {i j k : I}

open DiagramForcing DiagramSelection LocalClasses
variable {V κ P : Type 1}

private def bitGraph (c : Bits V κ) : ShortPool κ ((V × κ) × Bool) :=
  ⟨fun x => c.bit x.1.1 x.1.2 x.2,by
    obtain ⟨L,s,f,w⟩ := c.thin
    let put (x : {z : (V × κ) × Bool // c.bit z.1.1 z.1.2 z.2}) :=
      Classical.choose (w _ _ _ x.property)
    refine ⟨L,s,put,?_⟩
    rintro ⟨⟨⟨i,y⟩,b⟩,h⟩ ⟨⟨⟨j,z⟩,d⟩,k⟩ t
    have u := (Classical.choose_spec (w i y b h)).symm.trans
      ((congrArg f t).trans (Classical.choose_spec (w j z d k)))
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj u)
    exact Subtype.ext (Prod.ext rfl (c.clear h k))⟩

omit [Index I] in
theorem Size.bits (v : Size I V) (w : Size I κ) : Size I (Bits V κ) := by
  apply (((v.prod w).prod Size.bool).supports w).via bitGraph
  intro c d e
  apply Bits.ext
  intro i y b
  exact iff_of_eq (congrArg (fun g : ShortPool κ ((V × κ) × Bool) => g.val ((i,y),b)) e)

omit [Index I] in
theorem Size.records (a : Size I P) (v : Size I V) (w : Size I κ) :
    Size I (P × V × Bits V κ) := a.prod (v.prod (v.bits w))

namespace Calendar
variable (o : Calendar I)
include o in
omit [Capacity I] in
theorem firstIn (p : I → Prop) (h : ∃ i, p i) :
    ∃ i, p i ∧ ∀ j, lt j i → ¬p j := by
  obtain ⟨i,u⟩ := h
  induction i using o.wf.induction with
  | h x ih =>
    by_cases t : ∃ j, lt j x ∧ p j
    · obtain ⟨j,v,w⟩ := t
      exact ih j v w
    exact ⟨x,u,fun j a b => t ⟨j,a,b⟩⟩

def least : Test.Pick I := fun p h =>
  ⟨Classical.choose (o.firstIn p h),(Classical.choose_spec (o.firstIn p h)).1⟩

def initialCodes : LocalClasses.Initial I where
  lt := lt
  wf := o.wf
  line i j := by
    by_cases e : i = j
    · exact .inr (.inl e)
    exact (o.line i j).elim (fun h => .inl ⟨h,e⟩) (fun h => .inr (.inr ⟨h,Ne.symm e⟩))
  bound := o.initial
  pick := o.least

def coder : Encoder I :=
  let h : Size I (Nat → Option I) := (Size.same I).option.seq
  Encoder.create (Classical.choose h) (Classical.choose_spec h) o.least
end Calendar
end Construction
end
end DiagramStage
#print axioms DiagramStage.Construction.Size.records
#print axioms DiagramStage.Construction.Calendar.initialCodes
#print axioms DiagramStage.Construction.Calendar.coder
