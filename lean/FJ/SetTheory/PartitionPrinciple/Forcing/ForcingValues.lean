import FJ.SetTheory.PartitionPrinciple.Forcing.LocalClasses.Components
import FJ.SetTheory.PartitionPrinciple.Forcing.Selection

/-!
Forcing values for names for subsets of a fixed family of distinct labels.
Here p ≤ q means q extends p. A membership value is a regular upward
predicate. Its quantifiers range only over ground conditions. This file
does not posit a generic filter or use a truth predicate.
-/
namespace DiagramForcing

open LiftedProbe (Order)
open LiftedProbe.Order (trans)
open DiagramSelection

variable {P I G : Type 1} [Order P]

def DenseHere (p : P) (A : P → Prop) := ∀ q, p ≤ q → ∃ r, q ≤ r ∧ A r

theorem DenseHere.restrict {p q : P} {A : P → Prop} (h : DenseHere p A)
    (pq : p ≤ q) : DenseHere q A :=
  fun r qr => h r (trans pq qr)

structure Value (P : Type 1) [Order P] where
  holds : P → Prop
  stronger : ∀ {p q}, p ≤ q → holds p → holds q
  regular : ∀ {p}, DenseHere p holds → holds p

namespace Value

def close (A : P → Prop) : Value P where
  holds p := DenseHere p A
  stronger pq h := h.restrict pq
  regular h := by
    intro q pq
    obtain ⟨r,qr,u⟩ := h q pq
    obtain ⟨s,rs,v⟩ := u r Order.rfl
    exact ⟨s,trans qr rs,v⟩

theorem close_intro {A : P → Prop} {p : P} (h : ∀ q, p ≤ q → A q) :
    (close A).holds p := fun q pq => ⟨q,Order.rfl,h q pq⟩

@[ext] theorem ext {A B : Value P} (h : ∀ p, A.holds p ↔ B.holds p) : A = B := by
  have e : A.holds = B.holds := funext fun p => propext (h p)
  cases A
  cases B
  simp_all only

end Value

abbrev Code (P I : Type 1) [Order P] := I → Value P

/-- Equality of two subsets forced at p. The labels have distinct names. -/
def Equates (p : P) (a b : Code P I) :=
  ∀ q, p ≤ q → ∀ i, (a i).holds q ↔ (b i).holds q

namespace Equates

variable {p q : P} {a b c : Code P I}

theorem refl (p : P) (a : Code P I) : Equates p a a := fun _ _ _ => Iff.rfl
theorem symm (h : Equates p a b) : Equates p b a := fun q k i => (h q k i).symm
theorem chain (h : Equates p a b) (k : Equates p b c) : Equates p a c :=
  fun q u i => (h q u i).trans (k q u i)

theorem up (h : Equates p a b) (pq : p ≤ q) : Equates q a b :=
  fun r k => h r (trans pq k)

theorem dense (h : DenseHere p (fun q => Equates q a b)) : Equates p a b := by
  intro q pq i
  constructor
  · intro u
    apply (b i).regular
    intro r qr
    obtain ⟨s,rs,hs⟩ := h r (trans pq qr)
    exact ⟨s,rs,(hs s Order.rfl i).mp ((a i).stronger (trans qr rs) u)⟩
  · intro v
    apply (a i).regular
    intro r qr
    obtain ⟨s,rs,hs⟩ := h r (trans pq qr)
    exact ⟨s,rs,(hs s Order.rfl i).mpr ((b i).stronger (trans qr rs) v)⟩

end Equates

def equals (a b : Code P I) : Value P where
  holds p := Equates p a b
  stronger pq h := h.up pq
  regular := Equates.dense

/-- Permutations preserve extensions of conditions. -/
class OrderedAction (G P : Type 1) [Group G] [Order P] [Action G P] : Prop where
  mono : ∀ (g : G) {p q : P}, p ≤ q → g • p ≤ g • q

variable [Group G] [Action G P] [Action G I] [OrderedAction G P]

theorem move_le (g : G) {p q : P} : g • p ≤ g • q ↔ p ≤ q := by
  refine ⟨fun h => ?_, OrderedAction.mono g⟩
  simpa only [cancelAct] using OrderedAction.mono (Inv.inv g) h

theorem DenseHere.move (g : G) {p : P} {A : P → Prop} :
    DenseHere (g • p) A ↔ DenseHere p (fun r => A (g • r)) := by
  constructor
  · intro h q pq
    obtain ⟨u,qu,e⟩ := h _ (OrderedAction.mono g pq)
    refine ⟨Inv.inv g • u,?_,by simpa only [undoAct] using e⟩
    simpa only [cancelAct] using OrderedAction.mono (Inv.inv g) qu
  · intro h q pq
    have pq' : p ≤ Inv.inv g • q := by
      simpa only [cancelAct] using OrderedAction.mono (Inv.inv g) pq
    obtain ⟨u,qu,e⟩ := h _ pq'
    exact ⟨g • u,by simpa only [undoAct] using OrderedAction.mono g qu,e⟩

def send (g : G) (a : Code P I) : Code P I := fun i =>
  { holds := fun p => (a (Inv.inv g • i)).holds (Inv.inv g • p)
    stronger := fun pq h => Value.stronger _ (OrderedAction.mono (Inv.inv g) pq) h
    regular := fun h => Value.regular _ ((DenseHere.move (Inv.inv g)).mpr h) }

theorem sent (g : G) (a : Code P I) (p : P) (i : I) :
    (send g a (g • i)).holds (g • p) ↔ (a i).holds p := by
  simp only [send, cancelAct]

theorem Equates.move (g : G) {p : P} {a b : Code P I} (e : Equates p a b) :
    Equates (g • p) (send g a) (send g b) := by
  intro q h i
  exact e _ (by simpa only [cancelAct] using OrderedAction.mono (Inv.inv g) h) _

theorem sendIdent (a : Code P I) : send (1 : G) a = a := by
  have e : Inv.inv (1 : G) = 1 :=
    (Group.right _).symm.trans (Group.left_inv 1)
  exact funext fun i => Value.ext fun p => by simp only [send,e,Action.ident]

theorem sendMul (g h : G) (a : Code P I) :
    send (g*h) a = send g (send h a) := by
  have e : Inv.inv (g*h) = Inv.inv h * Inv.inv g := by
    calc Inv.inv (g*h)
      _ = Inv.inv (g*h) * ((g*h) * (Inv.inv h * Inv.inv g)) := by
        rw [Group.assoc g h,← Group.assoc h, Group.right_inv, Group.left,
          Group.right_inv, Group.right]
      _ = _ := by rw [← Group.assoc,Group.left_inv,Group.left]
  exact funext fun i => Value.ext fun p => by simp only [send,e,Action.compose]

end DiagramForcing

#print axioms DiagramForcing.Equates.dense
#print axioms DiagramForcing.Equates.move
