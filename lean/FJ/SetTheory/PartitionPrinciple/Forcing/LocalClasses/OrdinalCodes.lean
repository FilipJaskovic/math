import FJ.SetTheory.PartitionPrinciple.Forcing.LocalClasses.CodeAssignment

/-! Ground parameters for coding. Choose the least code of a sequence
modulo eventual equality. For new subsets of the coding ordinal, only
use recursion with its fixed wellorder. -/
namespace LocalClasses
open LiftedProbe (Order)
open LiftedProbe.Order (trans)
open DiagramSelection DiagramForcing
noncomputable section

variable {D G M Ω : Type 1} [Order D] [Group G] [Action G D] [OrderedAction G D]


namespace Encoder

def eqv (x y : Nat → Option M) := ∃ N, ∀ n ≥ N, x n = y n
theorem flip {x y : Nat → Option M} (h : eqv x y) : eqv y x :=
  let ⟨i,p⟩ := h
  ⟨i,fun j k => (p j k).symm⟩

theorem combine {x y z : Nat → Option M} (h : eqv x y) (k : eqv y z) : eqv x z :=
  let ⟨i,p⟩ := h
  let ⟨j,q⟩ := k
  ⟨max i j, fun n a => (p n (Nat.max_le.mp a).1).trans (q n (Nat.max_le.mp a).2)⟩

variable (e : (Nat → Option M) → M) (p : Test.Pick M)

def choices (x : Nat → Option M) (i : M) := ∃ y, eqv x y ∧ e y = i
theorem ready (x : Nat → Option M) : ∃ i, choices e x i :=
  ⟨_,x,⟨0,fun _ _ => rfl⟩,rfl⟩

def create (h : Function.Injective e) (p : Test.Pick M) : Encoder M where
  run x := (p _ (ready e x)).val
  separates := by
    intro x y
    constructor
    · intro k
      obtain ⟨v,a,l⟩ := (p _ (ready e x)).property
      obtain ⟨w,b,r⟩ := (p _ (ready e y)).property
      have b' := h (l.trans (k.trans r.symm))
      subst w
      exact combine a (flip b)
    intro u
    have z : choices e x = choices e y := by
      funext i
      apply propext
      constructor
      · rintro ⟨v,a,l⟩; exact ⟨v,combine (flip u) a,l⟩
      rintro ⟨v,a,l⟩; exact ⟨v,combine u a,l⟩
    exact Test.pickEq p z _ _

end Encoder

/-- The coding ordinal does not inject into a proper initial segment. -/
structure Initial (M : Type 1) where
  lt : M → M → Prop
  wf : WellFounded lt
  line : ∀ i j, lt i j ∨ i = j ∨ lt j i
  bound : ∀ i, ¬ ∃ f : M → {j // lt j i}, Function.Injective f
  pick : Test.Pick M

namespace Initial
variable (o : Initial M)

def free (s : M → Prop) (i : M) (xs : ∀ j, o.lt j i → M) (x : M) :=
  s x ∧ ∀ j h, xs j h ≠ x

theorem left (s : M → Prop) (l : Large s) (i : M) (xs : ∀ j, o.lt j i → M) :
    ∃ x, o.free s i xs x := by
  obtain ⟨f,h,r⟩ := l
  apply Classical.byContradiction
  intro k
  have u : ∀ a : M, ∃ j : {j // o.lt j i}, xs j.val j.property = f a := by
    intro a
    apply Classical.byContradiction
    intro e
    exact k ⟨f a,r a,fun j b m => e ⟨⟨j,b⟩,m⟩⟩
  apply o.bound i
  refine ⟨fun a => Classical.choose (u a),?_⟩
  intro a b e
  have v := Classical.choose_spec (u a)
  dsimp only at e
  rw [e] at v
  exact h (v.symm.trans (Classical.choose_spec (u b)))

def step (s : M → Prop) (i : M) (xs : ∀ j, o.lt j i → M) : M := by
  classical
  exact if h : ∃ x, o.free s i xs x then (o.pick _ h).val else i

def enumerate (s : M → Prop) := o.wf.fix (C:=fun _ => M) (o.step s)

theorem used {s} (p : Large s) (i : M) :
    s (o.enumerate s i) ∧ ∀ j, o.lt j i → o.enumerate s j ≠ o.enumerate s i := by
  have a : o.enumerate s i = o.step s i (fun j _ => o.enumerate s j) :=
    WellFounded.fix_eq _ _ _
  rw [a]
  unfold step
  have l := o.left s p i (fun j _ => o.enumerate s j)
  rw [dif_pos l]
  exact (o.pick _ l).property

def slots : Slots M where
  next := o.enumerate
  inside p i := (o.used p i).1
  inj := by
    intro s p i j e
    rcases o.line i j with a|a|a
    · exact ((o.used p j).2 i a e).elim
    · exact a
    exact ((o.used p i).2 j a e.symm).elim

end Initial
end
end LocalClasses
#print axioms LocalClasses.Encoder.create
#print axioms LocalClasses.Initial.slots
