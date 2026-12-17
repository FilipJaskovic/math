import FJ.SetTheory.PartitionPrinciple.Diagrams.Construction.Margins
import FJ.SetTheory.PartitionPrinciple.Diagrams.Construction.Initial
import FJ.SetTheory.PartitionPrinciple.Diagrams.Construction.Tower

/-! The first stage and the union step for the horizontal margins. -/
namespace DiagramStage
open LiftedProbe HorizontalProbe HorizontalWords
open Order (trans)
noncomputable section
namespace Heights

variable {X Y Z : Type 1} [Order X] [Order Y] [Order Z]

namespace Base
open Initial

def r : Nat → Rat
  | 0 => 1/2
  | n+1 => (1+r n)/2

theorem between (n : Nat) : 0 < r n ∧ r n < 1 := by
  induction n with
  | zero => rw [r]; grind
  | succ n ih => rw [r]; grind

theorem mono {n m : Nat} (h : n ≤ m) : r n ≤ r m := by
  induction h with
  | refl => exact Rat.le_refl
  | @step m k ih =>
    rw [r]
    have b := between m
    grind

def weight (x : Power) : Weight :=
  ⟨r x.n,(1-r x.n)/4,(between _).1,(between _).2,
    by have h := between x.n; grind,by have h := between x.n; grind⟩

theorem valid : Sound weight := by
  intro x y l t
  have e : x.n < y.n := Nat.lt_of_not_ge t
  have m := mono e
  rw [r] at m
  have n := between x.n
  refine ⟨(1-r x.n)/4,by grind,?_,?_⟩
  · simp only [weight]; grind
  intro u _ a
  have b : x.n < u.n := Nat.lt_of_not_ge a
  have k := mono (Nat.le_of_lt b)
  simp only [weight]
  grind

end Base

variable {I : Type 1} [Index I] {i j k : I} {F : Series I} {w : ∀ i, F.X i → Weight}
structure Coherent (F : Series I) (w : ∀ i, F.X i → Weight) : Prop where
  sound : ∀ i, Sound (w i)
  later : ∀ {i j} (a : i ≤ j), Lasts (F.lift a) (w i) (w j)

namespace Coherent
variable (c : Coherent F w)
def weight (w : ∀ i, F.X i → Weight) (x : F.Limit) : Weight :=
  w (F.represented x).choose (F.represented x).choose_spec.choose

include c
theorem evaluate (x : F.X i) : weight w (F.inc i x) = w i x := by
  generalize h : F.inc i x = v
  let j := (F.represented v).choose
  let y : F.X j := (F.represented v).choose_spec.choose
  have t : v = F.inc j y := (F.represented v).choose_spec.choose_spec
  obtain ⟨k,p,q⟩ := Index.later i j
  have m := F.inject ((F.move p x).trans ((h.trans t).trans (F.move q y).symm))
  exact ((c.later q).1 y).symm.trans ((congrArg (w k) m.symm).trans ((c.later p).1 x))

theorem stable (i : I) : Lasts (F.toLimit i) (w i) (weight w) := by
  refine ⟨fun x => c.evaluate x,?_⟩
  intro x y b e h z a n
  obtain ⟨j,p,u,rfl⟩ := F.above i z
  change F.inc j u ≤ F.inc i y at a
  change ¬ F.inc j u ≤ F.inc i x at n
  rw [← F.move p y] at a
  rw [← F.move p x] at n
  rw [c.evaluate]
  exact (c.later p).2 e h _ (F.order.mp a) (fun t => n (F.order.mpr t))

theorem valid : Sound (weight w) := by
  intro x y l n
  obtain ⟨i,a,b,rfl,rfl⟩ := F.pair x y
  exact (c.stable i).gap (F.order.mp l) (c.sound _ (F.order.mp l) (fun t => n (F.order.mpr t)))

end Coherent
end Heights
end
end DiagramStage

#print axioms DiagramStage.Heights.Base.valid
#print axioms DiagramStage.Heights.Coherent.valid
