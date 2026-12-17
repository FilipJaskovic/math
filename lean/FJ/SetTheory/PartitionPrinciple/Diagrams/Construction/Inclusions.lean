import FJ.SetTheory.PartitionPrinciple.Diagrams.Construction.Request
import FJ.SetTheory.PartitionPrinciple.Diagrams.Construction.Placement

/-!
Morphisms between stages of the two-sorted construction.
The common lower bound condition on the old points handles both
preservation of joins and reflection of compatibility.
-/
namespace DiagramStage
open LiftedProbe HorizontalProbe HorizontalWords
open Order (trans)
open DiagramStage.System (endpt root fits)
noncomputable section

variable {P Q R T U V : Type 1} [Monoid T] [Order P] [Mul P] [System P T]
  [Monoid U] [Order Q] [Mul Q] [System Q U]
  [Monoid V] [Order R] [Mul R] [System R V]

structure EmbedOrder (X Y : Type 1) [Order X] [Order Y] where
  run : X → Y
  cmp : ∀ {x y}, run x ≤ run y ↔ x ≤ y
  refine : ∀ {x y z}, run x ≤ z → run y ≤ z →
    ∃ w, x ≤ w ∧ y ≤ w ∧ run w ≤ z

namespace EmbedOrder
variable {X Y Z : Type 1} [Order X] [Order Y] [Order Z] (f : EmbedOrder X Y)
  {x y z : X}

theorem mono (k : x ≤ y) : f.run x ≤ f.run y := f.cmp.mpr k
theorem inj : Function.Injective f.run := fun _ _ h =>
  Order.antisymm (f.cmp.mp (leOfEq h)) (f.cmp.mp (leOfEq h.symm))

theorem keep (j : Join x y z) : Join (f.run x) (f.run y) (f.run z) := by
  refine ⟨f.mono j.left,f.mono j.right,?_⟩
  intro w l r
  obtain ⟨u,a,b,c⟩ := f.refine l r
  exact trans (f.mono (j.least a b)) c

theorem no (n : ¬Compatible x y) : ¬Compatible (f.run x) (f.run y) := by
  rintro ⟨_,l,r⟩
  obtain ⟨u,a,b,_⟩ := f.refine l r
  exact n ⟨u,a,b⟩

def nothing (X : Type 1) [Order X] : EmbedOrder X X where
  run x := x
  cmp := Iff.rfl
  refine x y := ⟨_,x,y,Order.rfl⟩

def thenWith (g : EmbedOrder Y Z) : EmbedOrder X Z where
  run x := g.run (f.run x)
  cmp := g.cmp.trans f.cmp
  refine x y := by
    obtain ⟨_,a,b,c⟩ := g.refine x y
    obtain ⟨u,d,e,w⟩ := f.refine a b
    exact ⟨u,d,e,trans (g.mono w) c⟩
end EmbedOrder

structure Pass (P Q : Type 1) {T U : Type 1} [Monoid T] [Order P] [Mul P] [System P T]
    [Monoid U] [Order Q] [Mul Q] [System Q U] where
  low : EmbedOrder T U
  high : EmbedOrder P Q
  unit : low.run 1 = 1
  mul : ∀ x y, low.run (x*y) = low.run x * low.run y
  upper : ∀ x, endpt (high.run x) = low.run (endpt x)
  active : ∀ x, root (high.run x) = low.run (root x)
  prod : ∀ {x y}, fits x y → high.run (x*y) = high.run x * high.run y

namespace Pass
variable (f : Pass P Q)

theorem allowed {x y : P} : fits (f.high.run x) (f.high.run y) ↔ fits x y := by
  unfold fits Composable
  rw [f.upper,f.active,f.active,←f.mul]
  exact f.low.cmp

theorem number {x : P} : System.source (f.high.run x) = f.low.run (System.source x) := by
  apply Monoid.cancel (x := endpt (f.high.run x))
  rw [System.sourceEq,f.active,f.upper,←f.mul,System.sourceEq]

theorem first : f.high.run System.identity = System.identity := by
  apply System.unique _ System.top
  · rw [f.active,System.base,f.unit,System.base]
  rw [f.upper,System.top,f.unit]


def identity (P : Type 1) {T : Type 1} [Monoid T] [Order P] [Mul P] [System P T] : Pass P P where
  low := EmbedOrder.nothing T
  high := EmbedOrder.nothing P
  unit := rfl
  mul _ _ := rfl
  upper _ := rfl
  active _ := rfl
  prod _ := rfl

def onward (g : Pass Q R) : Pass P R where
  low := f.low.thenWith g.low
  high := f.high.thenWith g.high
  unit := (congrArg g.low.run f.unit).trans g.unit
  mul x y := (congrArg g.low.run (f.mul x y)).trans (g.mul _ _)
  upper x := (g.upper _).trans (congrArg g.low.run (f.upper x))
  active x := (g.active _).trans (congrArg g.low.run (f.active x))
  prod k := (congrArg g.high.run (f.prod k)).trans (g.prod (f.allowed.mpr k))

def send (D : Request P T) : Request Q U where
  alpha := f.high.run D.alpha
  beta := f.high.run D.beta
  ret := f.high.run D.ret
  fullA := by rw [f.active,D.fullA,f.upper]
  fullB := by rw [f.active,D.fullB,f.upper]
  fullE := by rw [f.active,D.fullE,f.upper]
  b := by rw [f.upper,← f.unit]; exact fun e => D.b (f.low.inj e)
  e := by rw [f.upper,← f.unit]; exact fun e => D.e (f.low.inj e)
  row n := f.high.run (D.row n)
  first := by rw [f.upper,D.first,f.unit]
  under i := f.high.mono (D.under i)
  mono k := f.high.mono (D.mono k)
  horizontal := D.horizontal
  reached h := by
    obtain ⟨i,k⟩ := D.reached h
    exact ⟨i,by rw [f.active,f.active,k]⟩

theorem stop (D : Request P T) : (f.send D).stop = f.high.run D.stop := (f.prod D.fit).symm
theorem atPath (D : Request P T) (i : Nat) :
    (f.send D).pathVal i = f.low.run (D.pathVal i) := by
  unfold Request.pathVal
  cases k : D.horizontal <;> simp only [send,k,if_true,Bool.false_eq_true,if_false,f.active,f.upper]

end Pass

namespace Request
open LiftedIntervals
attribute [local instance] plan stage
variable [Joins T] (D : Request P T)

def out : Pass P D.New where
  low := {
    run := D.path.ofOld
    cmp := compare _
    refine := by
      intro x y r k l
      obtain ⟨_,⟨u,rfl⟩,a,b,c⟩ :=
        someOld (inBase D.path x) (inBase D.path y) k l
      exact ⟨u,(compare _).mp a,(compare _).mp b,c⟩ }
  high := {
    run := D.includeOld
    cmp := D.inclusion
    refine := by
      intro x y r k l
      obtain ⟨u,a,b⟩ := Position.preserve (a := D.base x) (b := D.base y) ⟨r,k,l⟩
      exact ⟨u.val,a.left,a.right,b.least k l⟩ }
  unit := rfl
  mul _ _ := rfl
  upper _ := rfl
  active _ := rfl
  prod := D.mapped

end Request


open MergerWords
namespace Padded
variable {L K : Type 1} [Action T K] [ChildLayer L P T K]

theorem common {x y : P} {r : Chain P L}
    (a : Chain.one x ≤ r) (b : Chain.one y ≤ r) :
    ∃ u, x ≤ u ∧ y ≤ u ∧ Chain.one u ≤ r := by
  induction r with
  | one z => exact ⟨z,Chain.firstLe.mp a,Chain.firstLe.mp b,Order.rfl⟩
  | step w c ih =>
    obtain ⟨t,l,k,r⟩ := ih (Chain.before a (Nat.zero_le _)) (Chain.before b (Nat.zero_le _))
    exact ⟨t,l,k,Chain.Under.earlier r⟩

variable [Joins T]
def out (P L : Type 1) {T K : Type 1} [Monoid T] [Action T K] [Order P] [Mul P] [System P T]
    [ChildLayer L P T K] [Joins T] : Pass P (Padded P L) where
  low := {
    run := Word.old
    cmp := Word.oldLE
    refine := by
      intro x y w h k
      obtain ⟨_,l,r,u,m⟩ := Word.commonLevel h k rfl
      obtain ⟨_,rfl⟩ := Word.rankZero m
      exact ⟨_,Word.oldLE.mp l,Word.oldLE.mp r,u⟩ }
  high := {
    run := prior
    cmp := orderPrior
    refine := by
      intro x y r k l
      obtain ⟨u,a,b,c⟩ := common (x := x) (y := y) (r := r.main) k.1 l.1
      exact ⟨u,a,b,lower (u := .one u) trivial c⟩ }
  unit := rfl
  mul _ _ := rfl
  upper _ := rfl
  active _ := rfl
  prod := fun k => (priorMul k).symm

end Padded
end
end DiagramStage

#print axioms DiagramStage.Request.out
#print axioms DiagramStage.Padded.out
