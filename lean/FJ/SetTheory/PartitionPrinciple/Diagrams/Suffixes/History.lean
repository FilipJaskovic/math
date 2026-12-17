import FJ.SetTheory.PartitionPrinciple.Diagrams.Suffixes.ChangeList
import FJ.SetTheory.PartitionPrinciple.Diagrams.Suffixes.GateList

/-! Verification of the countable-list argument for a tower of the
recorded changes. Only increasing inclusion and exhaustion at cuts
remain as hypotheses on how they form the tower. -/
namespace HorizontalSuffix
open LiftedProbe HorizontalProbe HorizontalWords
open Order (trans)
open Monoid (assoc oneMul mulOne cancel leIff)
noncomputable section

variable {T U V : Type 1} [Monoid T] [Monoid U] [Monoid V]

variable {I : Type 1} [Order I]


def Record.full (r : Record T) := r.old.grow r.gen

structure History (I T : Type 1) [Order I] [Monoid T] where
  founded : WellFounded (@lt I _)
  line : ∀ i j : I, i ≤ j ∨ j ≤ i
  initial : T
  event : I → Record T
  first : ∀ i, (event i).old.mem initial
  chain : ∀ {j i}, lt j i → (event j).full.sub (event i).old
  prior : ∀ i x, (event i).old.mem x → (Part.span (fun y => y = initial)).mem x ∨
    ∃ j, lt j i ∧ (event j).full.mem x
  covers : ∀ x, (Part.span (fun y => y = initial)).mem x ∨ ∃ i, (event i).full.mem x

namespace History
variable (H : History I T)

def draft : Operations I T where
  founded := H.founded
  line := H.line
  initial := H.initial
  gen i := (H.event i).gen
  small i := (H.event i).small
  deps _ _ := False
  localDeps _ := ⟨fun _ => none,fun _ k => k.elim⟩
  prior h := h.elim

theorem base (s : I → Prop) : (Part.span (fun y => y = H.initial)).sub
    (H.draft.group s) := Part.included (by rintro _ rfl; exact H.draft.leaf _)

theorem before (i : I) : H.draft.past i = (H.event i).old := by
  induction i using H.founded.induction with
  | h i ih =>
    apply Part.eq
    · exact H.draft.groupSub (H.first i) (fun _ p _ k => H.chain p (Part.after k))
    intro x h
    rcases H.prior i x h with u|⟨j,q,p⟩
    · exact H.base _ u
    have m : (H.event j).full = H.draft.thru j := by
      rw [H.draft.pastStep,ih j q]; rfl
    rw [m] at p
    exact H.draft.monotone (fun _ k => ltSide k q) p

theorem thru (i : I) : H.draft.thru i = (H.event i).full := by
  rw [H.draft.pastStep,H.before]; rfl

theorem pick (i : I) :
    ∃ s : I → Prop, Thin s ∧ (∀ j, s j → lt j i) ∧
      ∀ x, (H.event i).params x → (H.draft.group s).mem x := by
  let a := H.event i
  have b : ∀ x, a.params x → (H.draft.past i).mem x := by
    rw [H.before]; exact a.prior
  let J := fun x : {x // a.params x} =>
    Classical.choose (H.draft.picks (s:=fun j => lt j i) (b x.1 x.2))
  have r := fun x : {x // a.params x} =>
    Classical.choose_spec (H.draft.picks (s:=fun j => lt j i) (b x.1 x.2))
  let s := fun j => ∃ x, ∃ p : a.params x, J ⟨x,p⟩ j
  have sm : Thin s := by
    have g : Thin (fun j => ∃ x, a.params x ∧ ∃ p : a.params x, J ⟨x,p⟩ j) :=
      a.count.fibers (f:=fun x j => ∃ p : a.params x, J ⟨x,p⟩ j) (by
        intro x h
        exact (r ⟨x,h⟩).1.shrink (fun _ ⟨_,q⟩ => q))
    exact g.shrink (fun j ⟨x,p,q⟩ => ⟨x,p,p,q⟩)
  exact ⟨s,sm,fun j ⟨x,p,q⟩ => (r ⟨x,p⟩).2.1 j q,fun x h =>
    H.draft.monotone (s:=J ⟨x,h⟩) (fun _ u => ⟨x,h,u⟩) (r ⟨x,h⟩).2.2⟩

def ops : Operations I T := { H.draft with
  deps i := Classical.choose (H.pick i)
  localDeps i := (Classical.choose_spec (H.pick i)).1
  prior := fun {i j} h => (Classical.choose_spec (H.pick i)).2.1 j h }

theorem rules : H.ops.Sound := by
  constructor
  · intro x
    rcases H.covers x with a|⟨i,h⟩
    · exact H.base _ a
    rw [←H.thru] at h
    exact H.draft.monotone (t:=fun _ => True) (fun _ _ => trivial) h
  · intro i
    change Pair (H.draft.past i) (H.draft.thru i)
    rw [H.before,H.thru]
    exact (H.event i).birth
  intro i C D k s r
  change D.sub (H.draft.past i) at s
  rw [H.before] at s
  refine (H.event i).selected k s ?_
  have p : (H.draft.group (H.ops.deps i)).sub C := H.draft.groupSub r.1 r.2
  exact fun x h => p ((Classical.choose_spec (H.pick i)).2.2 x h)

include H in
theorem lists (n : Nat → T) : Nonempty (GateList n) := H.ops.lists H.rules n

end History
end
end HorizontalSuffix
#print axioms HorizontalSuffix.History.rules
#print axioms HorizontalSuffix.History.lists
