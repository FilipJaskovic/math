import FJ.SetTheory.PartitionPrinciple.Models.CountableGround.Late
import FJ.SetTheory.PartitionPrinciple.Forcing.Ground.ShortAntichains

/-! Two ways to register binary tests. If the row length absorbs countable
sequences, a closed stock of the same size suffices. Otherwise use only
finite arity and retain a countable stock including the actual answers. -/

namespace CountableGround
open DiagramForcing LocalClasses
open DiagramStage.Construction
open LiftedProbe (Order)
open Closure (Bound)
noncomputable section
universe u v
variable [ArraySize] {X : Type u} {Y : Type v} {D I A : Type 1} [Order D]
local notation "K" => ArraySize.K

namespace Event

abbrev Bin (I : Type 1) := Bits I K
abbrev File (X : Type u) (I : Type 1) := X ⊕ (Bin I → Prop)
abbrev Sheet (I : Type 1) := I → K → Bool

def Early (P : (X → Prop) → Prop) :=
  (Capacity K → Closure.Can K P) ∧ (¬Capacity K → Finite.Can P)

namespace Early
variable {P Q : (X → Prop) → Prop}

theorem usingRule (h : Early P) (f : ∀ u, P u → Q u) : Early Q :=
  ⟨fun c => (h.1 c).usingRule f,fun c => (h.2 c).usingRule f⟩

theorem fixed (h : ∀ u, P u) : Early P :=
  ⟨fun _ => Closure.Can.fixed h,fun _ => Finite.Can.fixed h⟩

theorem get (x : X) : Early (fun u => u x) :=
  ⟨fun c => letI := c; Closure.Can.get x,fun _ => Finite.Can.get x⟩

theorem given {a : Prop} (h : a → Early P) : Early (fun u => a → P u) :=
  ⟨fun c => Closure.Can.given fun k => (h k).1 c,fun c => Finite.Can.given fun k => (h k).2 c⟩

theorem and (h : Early P) (l : Early Q) : Early (fun u => P u ∧ Q u) :=
  ⟨fun c => letI := c; (h.1 c).and (l.1 c),fun c => (h.2 c).and (l.2 c)⟩

theorem all {T : Y → (X → Prop) → Prop} (b : Size Nat Y) (h : ∀ i, Early (T i)) :
    Early (fun u => ∀ i, T i u) :=
  ⟨fun c => letI := c; Closure.Can.all (Size.nat.under b) fun i => (h i).1 c,
    fun c => Finite.Can.all b fun i => (h i).2 c⟩

theorem key {T : Y → (X → Prop) → Prop} (f : Y → X) (a : Function.Injective f)
    (h : ∀ i, Early (T i)) : Early (fun u => ∀ i, u (f i) → T i u) :=
  ⟨fun c => Closure.Can.key f a fun i => (h i).1 c,
    fun c => Finite.Can.key f a fun i => (h i).2 c⟩

theorem rich [c : Capacity K] (h : Closure.Can K P) : Early P :=
  ⟨fun _ => h,fun n => (n c).elim⟩

end Early

def ticket (c : Bin I) : File X I := .inr (Eq c)

theorem ticketInj : Function.Injective (ticket (X:=X) (I:=I)) := by
  intro c d e
  exact (iff_of_eq (congrFun (Sum.inr.inj e) d)).mpr rfl

def attends (u : File X I → Prop) (F : Sheet I) :=
  ∀ E, u (.inr E) → reaches (grows id) E → ∃ c, c.Read F ∧ E c ∧ u (ticket c)

end Event
end
end CountableGround
