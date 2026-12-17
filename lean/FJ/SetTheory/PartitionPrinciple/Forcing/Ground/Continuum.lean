import FJ.SetTheory.PartitionPrinciple.Forcing.Ground.BinaryNames
import FJ.SetTheory.PartitionPrinciple.Forcing.Ground.ShortAntichains

/-! Cardinal parameters of the paper. The real bound is the only input
for building the diagram system at the first two uncountable cardinals.
The bound on subsets of the first uncountable cardinal is separate. -/
namespace DiagramStage.Construction
open DiagramForcing
noncomputable section

/-- CH in the choice ground. The reverse bound is Cantor's theorem. -/
class GroundCH : Prop where
  reals : Size GroundOmegaOne (GroundOmega → Prop)

/-- The additional arithmetic hypothesis in Corollary 16.3. -/
def GroundCH.next := Size GroundOmegaTwo (GroundOmegaOne → Prop)

theorem AboveSize.pairing {B : Type 1} (p : Pairing B) : Pairing (AboveSize B) where
  numbers := (compareSize (tooLarge B)).under p.numbers
  pairs := by
    have small (x : AboveSize B) : Size B (Prior prior x × Prior prior x) :=
      p.product (before x) (before x)
    have bound : Size (AboveSize B) (Σ x : AboveSize B, Prior prior x × Prior prior x) := by
      apply (timesBound p).via (fun d => (d.1,Classical.choose (small d.1) d.2))
      rintro ⟨i,u⟩ ⟨j,v⟩ e
      have z : i = j := (Prod.mk.inj e).1
      subst j
      exact congrArg (Sigma.mk i) (Classical.choose_spec (small i) (Prod.mk.inj e).2)
    apply bound.image (fun a => (a.2.1.val,a.2.2.val))
    rintro ⟨i,j⟩
    obtain ⟨x,h⟩ := bounded p (fun n => if n = 0 then i else j)
    exact ⟨⟨x,⟨i,by simpa using h 0⟩,⟨j,by simpa using h 1⟩⟩,rfl⟩

namespace Paper

theorem omegaOnePairs : Size (GroundOmega → Prop) GroundOmegaOne :=
  AboveSize.fits (noPower _)

theorem omegaInOne : Size GroundOmegaOne GroundOmega :=
  compareSize (AboveSize.tooLarge _)

theorem oneInTwo : Size GroundOmegaTwo GroundOmegaOne :=
  compareSize (AboveSize.tooLarge _)

theorem twoInThree : Size GroundOmegaThree GroundOmegaTwo :=
  compareSize (AboveSize.tooLarge _)

theorem twoInPower : Size (GroundOmegaOne → Prop) GroundOmegaTwo :=
  AboveSize.fits (noPower _)

theorem streams [GroundCH] : Size GroundOmegaOne (Nat → GroundOmegaOne) := by
  apply GroundCH.reals.under
  apply (Bits.pack omegaPairing (Size.same _) omegaOnePairs).via
    (fun f i => f i.down)
  exact fun _ _ h => funext fun i => congrFun h ⟨i⟩

instance oneCapacity [GroundCH] : Capacity GroundOmegaOne where
  numbers := omegaInOne.under omegaPairing.numbers
  streams := streams
  room n := (n omegaOneSmall).elim
  pool n := (n omegaOneSmall).elim

def rows := AboveSize.calendar omegaPairing

instance cuts : DiagramSelection.Cuts GroundOmegaOne where
  toLE := (AboveSize.index GroundOmega).toLE
  start := Index.first
  trans := @LiftedProbe.Order.trans GroundOmegaOne _
  bound := rows.long

theorem smallCut (a : GroundOmegaOne) : Size GroundOmega {x : GroundOmegaOne // x ≤ a} := by
  obtain ⟨b,h⟩ := AboveSize.later omegaPairing a
  apply (AboveSize.before b).via (fun t => ⟨t.val,
    AboveSize.strict.mp (HorizontalSuffix.ltSide t.property (AboveSize.strict.mpr h))⟩)
  exact fun _ _ e => Subtype.ext (congrArg (fun i : Prior AboveSize.prior b => i.val) e)

theorem prefixCodes [GroundCH] (a : GroundOmegaOne) :
    Size GroundOmegaOne ({x : GroundOmegaOne // x ≤ a} → Bool) :=
  Size.bool.family (omegaSmall.under (smallCut a))

theorem countableDomain {I : Type 1} (c : Bits I GroundOmegaOne) :
    Size Nat (Subtype c.domain) := c.short.count omegaOneSmall

theorem admitsCountableDomain {I : Type 1} {b : I → GroundOmegaOne → Bool → Prop}
    (h : Size Nat {p : I × GroundOmegaOne // ∃ v, b p.1 p.2 v}) : DiagramForcing.Thin b := by
  classical
  obtain ⟨f,i⟩ := h
  refine ⟨Nat,ShortIndex.nat,fun n => if e : ∃ p, f p = n then
    some (Classical.choose e).val else none,?_⟩
  intro x k v a
  let p : {p : I × GroundOmegaOne // ∃ v, b p.1 p.2 v} := ⟨(x,k),v,a⟩
  have u : ∃ t, f t = f p := ⟨_,rfl⟩
  exact ⟨f p,by simp only [dif_pos u,i (Classical.choose_spec u)]; rfl⟩

theorem antichains [GroundCH] {I : Type 1} (A : Bits I GroundOmegaOne → Prop)
    (h : Bits.Antichain A) : Size GroundOmegaOne (Subtype A) :=
  Bits.chainBound A h (Size.same _)

/-- The construction without either CH assumption. -/
abbrev Reals := GroundOmega → Prop
abbrev Mu := AboveSize Reals
abbrev Fresh := AboveSize Mu

theorem realSmall : Tiny Reals :=
  (show Tiny GroundOmega from ⟨Nat,omegaSmall⟩).functions (Tiny.base Prop)

instance continuum : Capacity Reals where
  numbers := omegaOnePairs.under (omegaInOne.under omegaPairing.numbers)
  streams := by
    apply (Bits.pack omegaPairing (Size.same _) (Size.same Reals)).via
      (fun f i => f i.down)
    exact fun _ _ h => funext fun i => congrFun h ⟨i⟩
  room n := (n realSmall).elim
  pool n := (n realSmall).elim

theorem kappaBound : Size Mu GroundOmegaOne :=
  (compareSize (AboveSize.tooLarge _)).under omegaOnePairs

theorem chainCondition {I : Type 1} (A : Bits I GroundOmegaOne → Prop)
    (h : Bits.Antichain A) : Size Reals (Subtype A) :=
  Bits.chainBound A h omegaOnePairs

theorem noCollapse {I X : Type 1} (x : Size Reals X)
    (R : X → Mu → Bits I GroundOmegaOne → Prop) (h : Bits.Functional R) :
    ∃ y, ¬ Bits.Values R y :=
  h.omits omegaOnePairs x

theorem smallRanges {I X Y : Type 1} (R : X → Y → Bits I GroundOmegaOne → Prop)
    (h : Bits.Functional R) :
    Size (X × Reals) (Subtype (Bits.Values R)) := by
  let u := fun x => h.one omegaOnePairs x
  let w (y : Subtype (Bits.Values R)) := Classical.choose y.property
  let a (y : Subtype (Bits.Values R)) : Subtype (Bits.Can R (w y)) :=
    ⟨y.val,Classical.choose_spec y.property⟩
  refine ⟨fun y => (w y,Classical.choose (u (w y)) (a y)),?_⟩
  intro y z e
  have k := (Prod.mk.inj e).1
  have eq (x t : X) (b : Subtype (Bits.Can R x)) (c : Subtype (Bits.Can R t))
      (d : x = t) (f : Classical.choose (u x) b = Classical.choose (u t) c) :
      b.val = c.val := by
    subst t
    exact congrArg Subtype.val (Classical.choose_spec (u x) f)
  exact Subtype.ext (eq _ _ (a y) (a z) k (Prod.mk.inj e).2)

end Paper
end
end DiagramStage.Construction

#print axioms DiagramStage.Construction.Paper.antichains
