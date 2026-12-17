import FJ.SetTheory.PartitionPrinciple.Diagrams.Lifts.Scheme

/-!
Realization of the alphabet hypotheses on the actual cuts of a
horizontal root. Nodes over z are all solutions of x p_i = z.
Different solutions at the same level need not have equal x.
-/
namespace LiftedIntervals
open LiftedProbe DiagramAlignments OldStages HorizontalProbe
open Monoid Cones Data Plan
open Order (trans)
attribute [local instance] mode
noncomputable section
variable {P H : Type 1} [Monoid H] [Step H] {d e : H}
variable {x y z : Cut P d}

def Band (x y : Cut P d) : Prop := ∃ s, Step.symbol s ∧ x.val*s = y.val
def Ended (z : Cut P d) : Prop := z.val * Step.b ≤ d

open Classical in
def tip (z : Cut P d) : Cut P d := if h : Ended z then ⟨z.val * Step.b,h⟩ else z

theorem tipVal (h : Ended z) : (tip z).val = z.val * Step.b := by
  simp only [tip,dif_pos h]

theorem longer (h : Ended z) : ¬tip z ≤ z := by
  intro k
  change (tip z).val ≤ z.val at k
  rw [tipVal h] at k
  exact Step.proper ((cancelLe z.val).mp (trans k (leOfEq (mulOne _).symm)))

theorem Band.increase (a : Band x y) : x ≤ y := by
  obtain ⟨s,_,k⟩ := a
  exact leIff.mpr ⟨s,k.symm⟩

variable [Data P H] [Original P H]

theorem Band.extend [Bands H] (a : Band y z) (f : Lift x y) : Band x z := by
  obtain ⟨p,h⟩ := At.someRep f
  obtain ⟨s,e,l⟩ := a
  exact ⟨_,Bands.add (Original.oldStep p) e,by rw [←assoc,h.valid.endpt,l]⟩

theorem Band.remove [Bands H] (a : Band x z) (f : Lift x y) (k : y ≤ z) :
    Band y z := by
  obtain ⟨p,h⟩ := At.someRep f
  obtain ⟨s,e,l⟩ := a
  have t : hor p ≤ s := by
    apply (cancelLe x.val).mp
    rw [h.valid.endpt,l]
    exact k
  obtain ⟨u,v,g⟩ := Bands.sub (Original.oldStep p) e t
  exact ⟨u,v,by rw [←h.valid.endpt,assoc,g,l]⟩

variable [Plan P H]

theorem bridgeDesc (h : Ended z) : Describes z (tip z) (beta : P) := by
  constructor
  · rw [betaEnd,tipVal h]
  · rw [betaRoot]
    exact (Cut.via _).mpr h

def bridge (h : Ended z) : Lift z (tip z) := lift (bridgeDesc h)

structure Node (z : Cut P d) where
  level : Nat
  cut : Cut P d
  op : enabled P
  route : cut.val * pos P level = z.val
  notYet : ¬Ended z

namespace Node
variable {i j k : Node z}

structure Follows (i j : Node z) : Prop where
  le : i.level ≤ j.level
  path : i.cut.val * hor (inc P le) = j.cut.val

theorem self (i : Node z) : Follows i i := by
  have eq : hor (inc P (Nat.le_refl i.level)) = 1 := by
    apply cancel (x := hor (row i.level : P))
    rw [mulOne]
    exact factorHor _
  exact ⟨Nat.le_refl _,by rw [eq,mulOne]⟩

theorem through (a : Follows i j) (l : j.level ≤ k.level) :
    i.cut.val * hor (inc P (Nat.le_trans a.le l)) =
      j.cut.val * hor (inc P l) := by
  have c : Fits (inc P a.le) (inc P l) := factorFits (mono a.le) (mono l)
  rw [incComp a.le l,horProduct c,←assoc,a.path]

theorem chain (a : Follows i j) (b : Follows j k) : Follows i k :=
  ⟨Nat.le_trans a.le b.le,(through a b.le).trans b.path⟩

theorem fork (a : Follows i j) (b : Follows i k) :
    ∃ l, Follows j l ∧ Follows k l := by
  rcases Nat.le_total j.level k.level with hk|hj
  · exact ⟨k,⟨hk,(through a hk).symm.trans b.path⟩,self _⟩
  · exact ⟨j,self _,⟨hj,(through b hj).symm.trans a.path⟩⟩

theorem incDesc (a : Follows i j) : Describes i.cut j.cut (inc P a.le) := by
  refine ⟨a.path,trans (incFits i.op a.le) ((Cut.via _).mpr ?_)⟩
  rw [i.route]
  exact z.bound

def next (a : Follows i j) : Lift i.cut j.cut := lift (incDesc a)

theorem nextComp (a : Follows i j) (b : Follows j k) :
    next (chain a b) = comp (next a) (next b) := by
  have h := (ofLift (incDesc a)).compAt (ofLift (incDesc b))
    (show Fits (inc P a.le) (inc P b.le) from factorFits (mono a.le) (mono b.le))
  unfold next
  rw [←incComp a.le b.le] at h
  exact (ofLift _).unique h

end Node

instance geometry [Bands H] : LiftedLetters.Geometry (Cut P d) where
  band := Band
  increasing := Band.increase
  extend f b := Band.extend b f
  strip f b k := Band.remove b f k
  shut := Ended
  boundary := tip
  strict := longer
  bridge := bridge
  Node := Node
  cut := Node.cut
  proper i := ⟨_,newPos i.level,i.route⟩
  before i := i.notYet
  follows := Node.Follows
  here := Node.self
  chain := Node.chain
  fork := Node.fork
  next := Node.next
  together := Node.nextComp

end
end LiftedIntervals
#print axioms LiftedIntervals.geometry
