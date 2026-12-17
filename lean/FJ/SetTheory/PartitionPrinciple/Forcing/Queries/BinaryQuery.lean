import FJ.SetTheory.PartitionPrinciple.Forcing.Ground.BinaryClosure
import FJ.SetTheory.PartitionPrinciple.Forcing.Names.UniformTests

/-! An infinitary propositional language for the first forcing.
All index sets, conditions and constant truth values in a query
are fixed in the ground. No function of an array is a primitive. -/

namespace DiagramForcing
open LiftedProbe (Order)
open DiagramSelection LocalClasses
noncomputable section
variable {I κ : Type 1}

inductive Query (I κ : Type 1) : Type 2 where
  | atom (c : Bits I κ)
  | fact (p : Prop)
  | neg (u : Query I κ)
  | any (ι : Type 1) (u : ι → Query I κ)

namespace Bits

theorem together {c d : Bits I κ} {F : I → κ → Bool} (u : c.Read F) (v : d.Read F) :
    ∃ t, t.Read F ∧ c.Extends t ∧ d.Extends t := by
  refine ⟨⟨fun i k w => c.bit i k w ∨ d.bit i k w,?_,Thin.union c.thin d.thin⟩,
    fun i k w h => h.elim (u i k w) (v i k w),
    fun _ _ _ h => .inl h,fun _ _ _ h => .inr h⟩
  intro i k a b g f
  exact (g.elim (u i k a) (v i k a)).symm.trans (f.elim (u i k b) (v i k b))

end Bits

namespace Query
variable {c d : Bits I κ} {F : I → κ → Bool}

def holds (F : I → κ → Bool) : Query I κ → Prop
  | atom c => c.Read F
  | fact p => p
  | neg u => ¬holds F u
  | any _ u => ∃ i, holds F (u i)

/-- A positive certificate. In the disjunction clause a particular
summand must already be certified. Regularization is unnecessary. -/
def cert : Query I κ → Bits I κ → Prop
  | atom c, d => c.Extends d
  | fact p, _ => p
  | neg u, d => ∀ t, d.Extends t → ¬cert u t
  | any _ u, d => ∃ i, cert (u i) d

theorem up (e : Query I κ) (h : c.Extends d) (m : e.cert c) : e.cert d := by
  induction e with
  | atom a => exact Bits.Extends.next m h
  | fact => exact m
  | neg u => exact fun t k => m t (h.next k)
  | any _ u k =>
    obtain ⟨i,v⟩ := m
    exact ⟨i,k i v⟩

def splits (e : Query I κ) (d : Bits I κ) := e.cert d ∨ (neg e).cert d

theorem dense (e : Query I κ) (c : Bits I κ) : c.Dense e.splits := by
  intro d _
  by_cases v : ∃ r, d.Extends r ∧ e.cert r
  · obtain ⟨r,h,f⟩ := v
    exact ⟨r,h,.inl f⟩
  exact ⟨d,Bits.Extends.self d,.inr fun _ h f => v ⟨_,h,f⟩⟩

def asks : Query I κ → Query I κ → Prop
  | atom _, _ => False
  | fact _, _ => False
  | neg u, x => x = u ∨ asks u x
  | any _ u, x => ∃ i, asks (u i) x

def meets (e : Query I κ) (F : I → κ → Bool) :=
  ∀ u, e.asks u → ∃ d, d.Read F ∧ u.splits d

theorem truth (e : Query I κ) (live : c.Read F) (gen : e.meets F) :
    e.holds F ↔ ∃ d, d.Read F ∧ c.Extends d ∧ e.cert d := by
  induction e with
  | atom a =>
    exact ⟨fun h => Bits.together live h,fun ⟨_,g,_,m⟩ i k b w => g i k b (m _ _ _ w)⟩
  | fact p => exact ⟨fun h => ⟨c,live,Bits.Extends.self _,h⟩,fun ⟨_,_,_,v⟩ => v⟩
  | neg u h =>
    have r := h (fun _ f => gen _ (.inr f))
    constructor
    · intro o
      obtain ⟨d,s,k⟩ := gen u (.inl rfl)
      obtain ⟨t,a,x,y⟩ := Bits.together live s
      rcases k with yes|no
      · exact (o (r.mpr ⟨_,a,x,up u y yes⟩)).elim
      exact ⟨t,a,x,up (neg u) y no⟩
    rintro ⟨d,p,_,k⟩ i
    obtain ⟨b,m,_,g⟩ := r.mp i
    obtain ⟨t,_,x,y⟩ := Bits.together p m
    exact k t x (up u y g)
  | any _ u h =>
    constructor
    · rintro ⟨i,a⟩
      obtain ⟨d,k,b,v⟩ := (h i (fun _ z => gen _ ⟨i,z⟩)).mp a
      exact ⟨_,k,b,i,v⟩
    rintro ⟨d,k,b,i,v⟩
    exact ⟨i,(h i (fun _ z => gen _ ⟨i,z⟩)).mpr ⟨_,k,b,v⟩⟩


def all (ι : Type 1) (u : ι → Query I κ) := neg (any ι (fun i => neg (u i)))
def both (a b : Query I κ) := all Two (fun l => match l with | .hi => a | .lo => b)
def either (a b : Query I κ) := any Two (fun l => match l with | .hi => a | .lo => b)

@[simp] theorem holds_all {W : Type 1} {u : W → Query I κ} :
    (all W u).holds F ↔ ∀ i, (u i).holds F := by
  change (¬∃ i, ¬(u i).holds F) ↔ _
  simp
def everyNat (u : Nat → Query I κ) := all (ULift.{1} Nat) (fun i => u i.down)

@[simp] theorem holds_everyNat {u : Nat → Query I κ} :
    (everyNat u).holds F ↔ ∀ i, (u i).holds F := by
  rw [everyNat,holds_all]
  exact ⟨fun h n => h ⟨n⟩,fun h i => h i.down⟩

@[simp] theorem holds_both {a b : Query I κ} :
    (both a b).holds F ↔ a.holds F ∧ b.holds F := by
  unfold both
  rw [holds_all]
  exact ⟨fun h => ⟨h .hi,h .lo⟩,fun ⟨x,y⟩ =>
    by rintro (_|_); exact y; exact x⟩
@[simp] theorem holds_either {a b : Query I κ} :
    (either a b).holds F ↔ a.holds F ∨ b.holds F := by
  change (∃ i : Two, (match i with | .hi => a | .lo => b).holds F) ↔ _
  exact ⟨by rintro ⟨(_|_),h⟩; exact .inr h; exact .inl h,
    fun h => h.elim (fun k => ⟨.hi,k⟩) (fun k => ⟨.lo,k⟩)⟩

end Query
end
end DiagramForcing

open DiagramForcing.Query
#print axioms dense
#print axioms truth
