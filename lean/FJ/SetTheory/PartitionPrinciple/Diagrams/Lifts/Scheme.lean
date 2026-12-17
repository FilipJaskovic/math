import FJ.SetTheory.PartitionPrinciple.Diagrams.Lifts.Translation

/-!
The input of an insertion. The old factors F_ij and A_i are
calculated by division. They determine the transition maps of
the open symbols and the coefficients when those symbols close.
-/
namespace LiftedIntervals
open LiftedProbe DiagramAlignments OldStages HorizontalProbe
open Monoid Cones Data
open Order (trans)
attribute [local instance] mode

class Bands (H : Type 1) [Monoid H] [Step H] : Prop where
  add : ∀ {x s : H}, Step.prior x → Step.symbol s → Step.symbol (x*s)
  sub : ∀ {x s : H}, Step.prior x → Step.symbol s → x ≤ s →
    ∃ t, Step.symbol t ∧ x*t = s

open HorizontalWords

instance {T S : Type 1} [Monoid T] [Symbols T S] [Joins T] : Bands (Element T S) where
  add := by
    rintro _ _ ⟨x,rfl⟩ ⟨s,rfl⟩
    exact ⟨_,Element.origSym x s⟩
  sub := by
    rintro _ _ ⟨x,rfl⟩ ⟨s,rfl⟩ l
    obtain ⟨r,rfl⟩ := Element.origLetter.mp l
    exact ⟨Element.symbol T r,⟨_,rfl⟩,Element.origSym x r⟩

variable {P H : Type 1} [Monoid H] [Step H] [Data P H] [Original P H]
variable {p q t r : P}

noncomputable def factorOf (k : p ≤ q) := Classical.choose (factor k)

theorem needed (k : p ≤ q) : Fits p (factorOf k) :=
  (Classical.choose_spec (factor k)).1

theorem factorEq (k : p ≤ q) : p * factorOf k = q :=
  (Classical.choose_spec (factor k)).2.symm

theorem factorHor (k : p ≤ q) : hor p * hor (factorOf k) = hor q :=
  (horProduct (needed k)).symm.trans (congrArg hor (factorEq k))

theorem factorAct (k : p ≤ q) : hor p * act (factorOf k) = act q :=
  (actProduct (needed k)).symm.trans (congrArg act (factorEq k))

theorem factorFits (k : p ≤ q) (l : q ≤ r) : Fits (factorOf k) (factorOf l) := by
  apply (cancelLe (hor p)).mp
  rw [factorAct,←assoc,factorHor]
  exact needed l

theorem factorChain (k : p ≤ q) (l : q ≤ r) :
    factorOf k * factorOf l = factorOf (trans k l) := by
  have kl := factorFits k l
  have pu : Fits p (factorOf k * factorOf l) :=
    trans (needed k) ((cancelLe _).mpr (active (Original.extendsLeft kl)))
  have e := (Original.compose (needed k) kl pu).2
  rw [factorEq k,factorEq l] at e
  have m := (Original.cancelOrder pu (needed (trans k l)))
  have n := (Original.cancelOrder (needed (trans k l)) pu)
  exact Order.antisymm (m.mp (leOfEq (e.symm.trans (factorEq _).symm)))
    (n.mp (leOfEq ((factorEq _).trans e)))

/-- A chain of given old positions below the old stopping position.
Only the open version requires the active roots below the new letter. -/
class Plan (P : Type 1) (H : outParam (Type 1)) [Monoid H] [Step H] [Data P H] [Original P H]
    where
  beta : P
  betaEnd : hor beta = Step.b
  betaRoot : act beta = Step.b
  target : P
  full : act target = hor target
  mark : H
  fresh : Step.symbol mark
  stop : mark * Step.b = hor target
  row : Nat → P
  mono : ∀ {i j}, i ≤ j → row i ≤ row j
  under : ∀ i, row i ≤ target
  visible : ∀ i, hor (row i) ≤ mark
  enabled : Prop
  ready : enabled → ∀ i, act (row i) ≤ mark

namespace Plan

variable [Plan P H] {i j k : Nat}

noncomputable def pos (P : Type 1) [Data P H] [Original P H] [Plan P H] (i : Nat) :=
  div (visible (P := P) i)

noncomputable def inc (P : Type 1) [Data P H] [Original P H] [Plan P H]
    (h : i ≤ j) := factorOf (mono (P := P) h)

noncomputable def terminal (P : Type 1) [Data P H] [Original P H] [Plan P H]
    (i : Nat) := factorOf (under (P := P) i)

theorem rowPos (i : Nat) :
    hor (row (P := P) i) * pos P i = mark P := mulDiv _

theorem newPos [Bands H] (i : Nat) : Step.symbol (pos P i) := by
  obtain ⟨t,f,e⟩ := Bands.sub (Original.oldStep (row i)) (fresh (P := P)) (visible (P := P) i)
  exact (cancel (e.trans (rowPos (P := P) i).symm)) ▸ f

theorem transition (h : i ≤ j) : hor (inc P h) * pos P j = pos P i := by
  apply cancel (x := hor (row i : P))
  unfold inc
  rw [←assoc,factorHor,rowPos,rowPos]

theorem incFits (op : enabled P) (h : i ≤ j) : act (inc P h) ≤ pos P i := by
  apply (cancelLe (hor (row i : P))).mp
  unfold inc
  rw [factorAct,rowPos]
  exact ready op j

theorem termEnd (i : Nat) : hor (terminal P i) = pos P i * Step.b := by
  apply cancel (x := hor (row i : P))
  unfold terminal
  rw [factorHor,←assoc,rowPos,stop]

theorem termRoot (i : Nat) : act (terminal P i) = pos P i * Step.b := by
  apply cancel (x := hor (row i : P))
  unfold terminal
  rw [factorAct,←assoc,rowPos,stop,full]

theorem incComp (h : i ≤ j) (l : j ≤ k) : inc P (Nat.le_trans h l) = inc P h * inc P l :=
  (factorChain (mono h) (mono l)).symm

theorem incTerm (h : i ≤ j) : terminal P i = inc P h * terminal P j :=
  (factorChain (mono h) (under j)).symm

end Plan
end LiftedIntervals


#print axioms LiftedIntervals.Plan.newPos
#print axioms LiftedIntervals.Plan.incTerm
