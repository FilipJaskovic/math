import FJ.SetTheory.PartitionPrinciple.Diagrams.Lifts.Interpret

/-!
Before a letter has reached its old exit, a successful comparison
with an old coefficient or a parallel letter already held.
-/
namespace LiftedIntervals
open HorizontalProbe LiftedProbe ProbeWords DiagramAlignments
open Monoid
open Order (trans)
open scoped LiftedLetters
attribute [local instance] mode
noncomputable section

variable {P H : Type 1} [Monoid H] [Step H] [Bands H] [Data P H] [Original P H] [Plan P H]
  {d e g x y : H}
open Data ProbeTests ProbeOrigin
open LiftedLetters (Symbol)

namespace Span
variable {a b : Span P d} {x y z : Cut P d}

theorem singleInj {p q : Symbol x y} (h : single p = single q) : p = q := by
  have k := Segment.mk.inj h
  have e := congrArg Subtype.val (eq_of_heq k.2.2)
  exact eq_of_heq (Word.more.inj e).2.1

theorem before (u : Shift d e)
    (k : a.size = 0 ∨ (One a ∧ a.right = b.right)) (l : One b)
    (n : ¬Ended (u.obj b.right))
    (h : (a.change (u.change P)).Below (b.change (u.change P))) :
    a.Below b := by
  have t : b.left = a.left := u.inj (Segment.start h)
  obtain ⟨x,z,p,rfl⟩ := l
  rcases k with k | ⟨⟨w,y,q,rfl⟩,r⟩
  · obtain ⟨w,y,f,rfl⟩ := plainOfZero k
    change x = w at t
    subst w
    rw [changePlain,changeSingle] at h
    exact (singleIff _ _).mpr (u.openDiv n ((singleIff _ _).mp h))
  change x = w at t
  change y = z at r
  subst w y
  rw [changeSingle,changeSingle] at h
  have m := singleInj (atSame h rfl)
  rw [u.openInj n m]
  exact Segment.refl _

end Span

namespace Position

variable {p q r : Position P H}

theorem still (k : letter p) (t : Restricts p q d) : letter q := by
  change Span.One q.arc
  rw [←Prefix.sameEnd t.below t.same]
  exact Span.One.change k _

theorem sameBelow {p q : Position P H} (t : p.root = q.root) :
    p ≤ q ↔ (p.widen (leOfEq t)).Below q.arc := by
  exact ⟨fun h => Prefix.inside h,fun h => ⟨_,h⟩⟩

theorem simpleZero (h : p.root = q.root) (k : size p = 0) :
    (p.widen (leOfEq h)).size = 0 := Nat.eq_zero_of_le_zero
      (Nat.le_trans (widenLen _) (Nat.le_of_eq k))

theorem before (k : Simple p q) (t : act p = act q) (l : Restricts q r d)
    (n : ¬edge (hor q) ≤ d) (h : p ≤ r) : p ≤ q := by
  have m : p.root = q.root := t
  let u := Shift.up (prior l.below)
  have e : ¬Ended (u.obj q.arc.right) := by
    change ¬(1*q.endpt)*Step.b ≤ r.root
    rw [oneMul,show r.root = d from l.root]
    exact n
  refine (sameBelow m).mpr (Span.before u ?_ k.2 e ?_)
  · rcases k.1 with ⟨z,_⟩|⟨s,r⟩
    · exact Or.inl (simpleZero m z)
    exact Or.inr ⟨Span.One.change s _,Cut.ext ((widenEnd _).trans r)⟩
  · change ((p.widen _).change ((Shift.up _).change P)).Below (q.widen _)
    rw [twice,Prefix.sameEnd l.below l.same]
    exact Prefix.inside h

theorem symbols (P : Type 1) [Data P H] [Original P H] [Plan P H] :
    ProbeOrigin.Symbols (Position P H) H where
  single := front
  project := project
  still := still
  before := before

end Position
end
end LiftedIntervals

#print axioms LiftedIntervals.Position.symbols
