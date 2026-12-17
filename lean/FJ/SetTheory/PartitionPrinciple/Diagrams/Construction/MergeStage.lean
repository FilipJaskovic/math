import FJ.SetTheory.PartitionPrinciple.Diagrams.Construction.Padding

/-!
Assembly of a new diagram system from a single new layer. The active
root of a composite retains the unused layers of the second factor.
-/
namespace DiagramStage
open LiftedProbe HorizontalProbe HorizontalWords MergerWords
open DiagramStage.System (endpt root fits)
open ChildLayer (tip last)
open Action (push)
open Monoid
open Order (trans)
noncomputable section

variable {P T L K : Type 1} [Monoid T] [Action T K] [Order P] [Mul P] [System P T] [ChildLayer L P T K]

namespace Padded
variable {a b c w : Padded P L} {p q : P} {x y : L} {d e : Word T K}


abbrev Matches (a b : Padded P L) := Composable finish root a b

theorem coreFit (h : Matches a b) : a.main.Fits b.main := by
  apply (b.pad.mul a.finish).before (trans a.pad.le h)
  rw [Word.rankProduct,Chain.ranks]
  exact Nat.le_add_right _ _

def glue (h : Matches a b) : Padded P L where
  main := a.main.splice b.main
  valid := Chain.goodSplice (coreFit h) a.valid b.valid
  root := a.finish * b.root
  pad := by
    rw [Chain.rootSplice (coreFit h) b.valid]
    exact b.pad.mul _

open Classical in
instance mul : Mul (Padded P L) where
  mul x y := if h : Matches x y then glue h else x

open Classical in
theorem compute (h : Matches a b) : a*b = glue h := by
  change (if k : Matches a b then glue k else a) = _
  exact dif_pos h

theorem core (h : Matches a b) : (a*b).main = a.main.splice b.main := by
  rw [compute h]
  rfl

theorem mulEnd (h : Matches a b) : (a*b).finish = a.finish*b.finish := by
  change (a*b).main.finish = _
  rw [core h,Chain.endSplice (coreFit h) b.valid]
  rfl

theorem mulRoot (h : Matches a b) : (a*b).root = a.finish*b.root := by
  rw [compute h]
  rfl

theorem extend (h : Matches a b) : a ≤ a*b := by
  rw [compute h]
  exact ⟨Chain.left (coreFit h) b.valid,h⟩

theorem divide (h : a ≤ b) : ∃ u, Matches a u ∧ b = a*u := by
  obtain ⟨v,q,k,e⟩ := Chain.factor h.1 b.valid
  obtain ⟨w,t⟩ := leIff.mp (trans a.bound h.2)
  have z : Extra v.level w := by
    apply Extra.cancel (x := a.finish)
    have m := b.pad
    rw [t,e,Chain.rootSplice k q] at m
    exact m
  let p : Padded P L := ⟨v,q,w,z⟩
  have l : Matches a p := trans h.2 (leOfEq t)
  exact ⟨p,l,ext (e.trans (core l).symm) (t.trans (mulRoot l).symm)⟩

theorem factorOrder (h : Matches a b) (k : Matches a c) :
    a*b ≤ a*c ↔ b ≤ c := by
  rw [compute h,compute k]
  exact and_congr (Chain.cancelOrder (coreFit h) (coreFit k) a.valid b.valid c.valid)
    (cancelLe a.finish)

theorem sameLeft (h : a ≤ b) (e : b.finish = a.finish) (k : Matches a c)
    (l : Matches b c) : a*c = b*c := by
  apply ext
  · rw [core k,core l]
    exact Chain.sameSplice h.1 e c.valid (coreFit k) (coreFit l)
  rw [mulRoot k,mulRoot l,e]

theorem assocFit (h : Matches a b) (k : Matches b c) (l : Matches a (b*c)) :
    Matches (a*b) c ∧ (a*b)*c = a*(b*c) := by
  have z : Matches (a*b) c := by
    unfold Matches Composable
    rw [mulRoot h,mulEnd h,assoc]
    exact (cancelLe _).mpr k
  refine ⟨z,ext ?_ ?_⟩
  · rw [core z,core l,core h,core k]
    exact Chain.associative (coreFit h) (coreFit k) c.valid
  rw [mulRoot z,mulEnd h,mulRoot l,mulRoot k,assoc]

def prior (p : P) : Padded P L := bare (u := Chain.one p) trivial

theorem priorEnd (p : P) : (prior p : Padded P L).finish = Word.old (endpt p) := rfl

theorem priorRoot (p : P) : (prior p : Padded P L).root = Word.old (System.root p) := rfl

theorem firstEnd :
    (prior System.identity : Padded P L).finish = 1 := congrArg Word.old System.top

theorem firstRoot :
    (prior System.identity : Padded P L).root = 1 := congrArg Word.old System.base

theorem first (a : Padded P L) : prior System.identity ≤ a := by
  refine ⟨Chain.initial a.main,?_⟩
  rw [firstRoot]
  exact HorizontalProbe.initial _

theorem unit (a : Padded P L) : prior System.identity * a = a := by
  have k : Matches (prior System.identity) a := by
    unfold Matches Composable
    rw [firstRoot]
    exact HorizontalProbe.initial _
  refine ext ((core k).trans (Chain.unit _)) ?_
  rw [mulRoot k,firstEnd,oneMul]

instance stage [Joins T] : System (Padded P L) (Word T K) where
  endpt := finish
  root := root
  bound := bound
  hor h := Chain.leFinish h.1
  active h := h.2
  vertical := vertical
  identity := prior System.identity
  top := firstEnd
  base := firstRoot
  initial := first
  unit := unit
  restrictTo := raise
  mulEnd := mulEnd
  mulRoot := mulRoot
  extend := extend
  divide := divide
  order := factorOrder
  sameLeft := sameLeft
  assoc := assocFit
  joins h := let ⟨_,k,l⟩ := h; intersections k l
end Padded
end
end DiagramStage
#print axioms DiagramStage.Padded.stage
