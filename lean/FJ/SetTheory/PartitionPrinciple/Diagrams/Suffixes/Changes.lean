import FJ.SetTheory.PartitionPrinciple.Diagrams.Suffixes.Operations

/-! Recording an extension inside a later monoid. Right factors of
two elements in an embedded stage are already elements of that stage.
An arbitrary factorization of an old element may involve a new prefix. -/
namespace HorizontalSuffix
open LiftedProbe HorizontalProbe HorizontalWords
open Order (trans)
open Monoid (assoc oneMul mulOne cancel leIff)
noncomputable section

variable {T U V : Type 1} [Monoid T] [Monoid U] [Monoid V]


namespace Inclusion
variable (a : Inclusion T U) (b : Inclusion U V)

def fromPass {P Q : Type 1} [Order P] [Order Q] [Mul P] [Mul Q]
    [DiagramStage.System P T] [DiagramStage.System Q U] (p : DiagramStage.Pass P Q) :
    Inclusion T U := ⟨p.low,p.unit,p.mul⟩

def comp : Inclusion T V where
  emb := a.emb.thenWith b.emb
  unit := (congrArg b.emb.run a.unit).trans b.unit
  product x y := (congrArg b.emb.run (a.product x y)).trans (b.product _ _)

def pull (C : Part U) : Part T where
  mem x := C.mem (a.emb.run x)
  unit := a.unit.symm ▸ C.unit
  mul := by
    intro x y h k
    rw [a.product]
    exact C.mul h k

theorem pulled {C D : Part U} (k : Pair C D) : Pair (a.pull C) (a.pull D) := by
  refine ⟨fun h => k.incl h,?_⟩
  intro x y h l
  change C.mem (a.emb.run (x*y)) at l
  rw [a.product] at l
  exact k.right h l

theorem recovered {C : Part U} (h : C.sub (a.send (Part.total T))) :
    a.send (a.pull C) = C := by
  apply Part.eq
  · rintro _ ⟨x,t,rfl⟩; exact t
  intro x k
  obtain ⟨y,_,rfl⟩ := h k
  exact ⟨y,k,rfl⟩

def moved (s : T → Prop) (x : U) := ∃ y, s y ∧ x = a.emb.run y

theorem into (s : T → Prop) (p : Thin s) : Thin (a.moved s) := p.image _

theorem doubled (C : Part T) : b.send (a.send C) = (a.comp b).send C := by
  apply Part.eq
  · rintro _ ⟨_,⟨y,h,rfl⟩,rfl⟩; exact ⟨y,h,rfl⟩
  rintro _ ⟨y,h,rfl⟩
  exact ⟨_,⟨y,h,rfl⟩,rfl⟩

theorem combine (s : U → Prop) (C : Part T) :
    b.send (C.add a.emb.run s) = ((a.comp b).send C).grow (b.moved s) := by
  apply Part.eq
  · rintro _ ⟨x,h,rfl⟩
    unfold run
    change Part.Words _ _ at h
    induction h with
    | one => rw [b.unit]; exact (Part.grow _ _).unit
    | letter k =>
      rcases k with ⟨x,t,rfl⟩|p
      · exact Part.before _ ⟨x,t,rfl⟩
      exact Part.after ⟨_,p,rfl⟩
    | product _ _ l r => rw [b.product]; exact (Part.grow _ _).mul l r
  apply Part.lifted
  · rintro _ ⟨x,t,rfl⟩; exact ⟨_,Part.old t,rfl⟩
  rintro _ ⟨x,h,rfl⟩
  exact ⟨x,Part.new h,rfl⟩

end Inclusion

/-- The local checks needed for a single operation. -/
structure Change (T U : Type 1) [Monoid T] [Monoid U] where
  inc : Inclusion T U
  gen : U → Prop
  params : T → Prop
  small : Thin gen
  count : Thin params
  covers : ∀ x, ((Part.total T).add inc.run gen).mem x
  birth : Pair (inc.send (Part.total T)) (Part.total U)
  selected : ∀ {C D : Part T}, Pair C D → (∀ x, params x → C.mem x) →
    Pair (C.add inc.run gen) (D.add inc.run gen)

/-- The data retained about the step in the final monoid. -/
structure Record (T : Type 1) [Monoid T] where
  old : Part T
  gen : T → Prop
  params : T → Prop
  small : Thin gen
  count : Thin params
  prior : ∀ x, params x → old.mem x
  birth : Pair old (old.grow gen)
  selected : ∀ {C D : Part T}, Pair C D → D.sub old → (∀ x, params x → C.mem x) →
    Pair (C.grow gen) (D.grow gen)


namespace Change

theorem all (r : Change T U) :
    (Part.total T).add r.inc.run r.gen = Part.total U :=
  Part.eq (fun _ => trivial) (fun {_} _ => r.covers _)

theorem step (r : Change T U) (b : Inclusion U V) :
    ((r.inc.comp b).send (Part.total T)).grow (b.moved r.gen) = b.send (Part.total U) := by
  rw [←r.inc.combine b,r.all]

def record (r : Change T U) (b : Inclusion U V) : Record V where
  old := (r.inc.comp b).send (Part.total T)
  gen := b.moved r.gen
  params := (r.inc.comp b).moved r.params
  small := b.into _ r.small
  count := (r.inc.comp b).into _ r.count
  prior := by rintro _ ⟨x,_,rfl⟩; exact ⟨x,trivial,rfl⟩
  birth := by
    rw [r.step b,←r.inc.doubled]
    exact b.skipped r.birth
  selected := by
    intro C D h g k
    let a := r.inc.comp b
    have q := r.selected (a.pulled h) (fun x t => k _ ⟨x,t,rfl⟩)
    have l := b.skipped q
    rw [r.inc.combine,r.inc.combine] at l
    have s : C.sub (a.send (Part.total T)) := fun x => g (h.incl x)
    rw [a.recovered s,a.recovered g] at l
    exact l

end Change
end
end HorizontalSuffix
#print axioms HorizontalSuffix.Change.record
