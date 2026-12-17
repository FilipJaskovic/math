import FJ.SetTheory.PartitionPrinciple.Diagrams.Construction.PresentationSize
import FJ.SetTheory.PartitionPrinciple.Diagrams.Construction.ProbeSize
import FJ.SetTheory.PartitionPrinciple.Diagrams.Construction.Iteration
import FJ.SetTheory.PartitionPrinciple.Diagrams.Suffixes.History
import FJ.SetTheory.PartitionPrinciple.Diagrams.Construction.OldMargins
import FJ.SetTheory.PartitionPrinciple.Diagrams.Construction.MergerMargins
import FJ.SetTheory.PartitionPrinciple.Diagrams.Construction.ProbeMargins

/-! Package the carrier types, their bounds and the data to be
transported. A link retains the margin, the return and every copy
record. A logged step also has the two horizontal cancellation laws. -/
namespace DiagramStage
open LiftedProbe HorizontalProbe HorizontalWords
open Order (trans)
open DiagramStage.System (endpt root fits)
noncomputable section

namespace Construction
open Heights HorizontalSuffix
variable {M : Type 1} [Capacity M]


structure Stage (M : Type 1) where
  T : Type 1
  P : Type 1
  [low : Monoid T]
  [joins : Joins T]
  [high : Order P]
  [mul : Mul P]
  [sys : System P T]
  lowBound : Size M T
  highBound : Size M P
  weight : T → Weight
  valid : Sound weight
  E : P
  full : root E = endpt E
  proper : endpt E ≠ 1

attribute [instance] Stage.low Stage.joins Stage.high Stage.mul Stage.sys
omit [Capacity M] in
theorem Stage.fresh (A : Stage M) : root A.E ≠ 1 := fun e => A.proper (A.full.symm.trans e)

def base (M : Type 1) [Capacity M] : Stage M where
  T := Initial.Power
  P := Initial.Cut
  lowBound := generators
  highBound := initialCuts
  weight := Base.weight
  valid := Base.valid
  E := Initial.E
  full := Initial.full
  proper := Initial.proper

structure Link (A B : Stage M) where
  use : Pass A.P B.P
  lasts : Lasts use.low A.weight B.weight
  preserves : use.Preserves
  mark : use.high.run A.E = B.E

variable {A B C D : Stage M}
namespace Link

def same (A : Stage M) : Link A A where
  use := Pass.identity A.P
  lasts := ⟨fun _ => rfl,fun _ e => e⟩
  preserves := fun h => h
  mark := rfl

def next (u : Link A B) (v : Link B C) : Link A C where
  use := u.use.onward v.use
  lasts := u.lasts.chain v.lasts
  preserves := Pass.Preserves.comp u.preserves v.preserves
  mark := (congrArg v.use.high.run u.mark).trans v.mark

omit [Capacity M]
theorem ext {u v : Link A B} (h : u.use = v.use) : u = v := by
  cases u; cases v; cases h; rfl

theorem sameNext (u : Link A B) : (same A).next u = u := ext (Pass.ext (fun _ => rfl) (fun _ => rfl))
theorem nextSame (u : Link A B) : u.next (same B) = u := ext (Pass.ext (fun _ => rfl) (fun _ => rfl))
theorem assoc (u : Link A B) (v : Link B C) (w : Link C D) :
    (u.next v).next w = u.next (v.next w) := ext (Pass.ext (fun _ => rfl) (fun _ => rfl))

def Logged (u : Link A B) :=
  ∃ r : Change A.T B.T, r.inc = Inclusion.fromPass u.use

end Link


theorem oneBit : Size Nat DiagramForcing.Two :=
  ⟨fun b => match b with | .hi => 1 | .lo => 0,by rintro (_|_) (_|_) <;> decide⟩

theorem trit : Size Nat (Option DiagramForcing.Two) :=
  ⟨fun b => match b with | none => 0 | some .lo => 1 | some .hi => 2,
    by rintro (_|(_|_)) (_|(_|_)) <;> decide⟩

theorem digits (n : Nat) : Size Nat (DiagramForcing.FiniteLabel n) := ⟨fun i => i.down.val,by rintro ⟨i⟩ ⟨j⟩ h; exact congrArg ULift.up (Fin.ext h)⟩

abbrev Task (A : Stage M) :=
  Request A.P A.T ⊕ Pattern DiagramForcing.Two A.P A.T ⊕ Pattern (Option DiagramForcing.Two) A.P A.T ⊕
    (Σ n, Pattern (DiagramForcing.FiniteLabel n) A.P A.T)

theorem tasks (A : Stage M) : Size M (Task A) :=
  (probeRequests A.highBound).sum ((tables oneBit A.lowBound A.highBound).sum
    ((tables trit A.lowBound A.highBound).sum
      (Size.nat.pair (fun n => tables (digits n) A.lowBound A.highBound))))

namespace Task

def move (u : Link A B) : Task A → Task B
  | .inl d => .inl (u.use.send d)
  | .inr (.inl d) => .inr (.inl (d.send u.use))
  | .inr (.inr (.inl d)) => .inr (.inr (.inl (d.send u.use)))
  | .inr (.inr (.inr ⟨n,d⟩)) => .inr (.inr (.inr ⟨n,d.send u.use⟩))

def run (u : Link A B) : Task A → Prop
  | .inl d => ∃ m, (u.use.send d).Carried m ∧ ∀ w, d.Carried w →
      Join m (u.use.high.run w) (u.use.send d).stop
  | .inr (.inl d) => d.Valid → Nonempty (d.send u.use).Solution
  | .inr (.inr (.inl d)) => d.Valid → Nonempty (d.send u.use).Solution
  | .inr (.inr (.inr ⟨_,d⟩)) => d.Valid → Nonempty (d.send u.use).Solution

/-- The fallback operation when a raw pattern is invalid. -/
def extra (A : Stage M) : Request A.P A.T where
  alpha := System.identity
  beta := A.E
  ret := A.E
  fullA := System.base.trans System.top.symm
  fullB := A.full
  fullE := A.full
  b := A.proper
  e := A.proper
  row _ := System.identity
  first := System.top
  under _ := Order.rfl
  mono _ := Order.rfl
  horizontal := false
  reached := by intro l; contradiction

end Task
end Construction
end
end DiagramStage
