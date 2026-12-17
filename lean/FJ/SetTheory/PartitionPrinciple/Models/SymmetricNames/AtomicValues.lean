import FJ.SetTheory.PartitionPrinciple.Models.SymmetricNames.ArbitraryRank

/-! Atomic forcing on trees, computed on a basis P for names with
conditions C. In the application P is the dense marked suborder. The
values are regular upward predicates with stronger conditions on the
right. All definitions in this file are ground computations. -/
namespace SymmetricTree
open DiagramForcing DiagramSelection LocalClasses
open LiftedProbe (Order)
open LiftedProbe.Order (trans)
open Tree
noncomputable section

variable {P C G ι α : Type 1} [Order P]

structure Basis (P C : Type 1) [Order P] where
  above : P → C → Prop
  mono : ∀ {p q c}, p ≤ q → above p c → above q c

namespace Basis
variable (R : Basis P C) {a : ι → Option C} {b : α → Option C}
  {x : ι → Name C} {y : α → Name C} {w z : Name C}
  {p q r : P} {A : P → Prop} {e : ι → α → Value P}

def live (p : P) : Option C → Prop
  | none => True
  | some c => R.above p c

theorem up {s} (k : p ≤ q) (h : R.live p s) : R.live q s := by
  cases s
  · trivial
  exact R.mono k h

def find (b : α → Option C) (v : α → Value P) (p : P) :=
  ∃ j, R.live p (b j) ∧ (v j).holds p

theorem find_up {v : α → Value P} (k : p ≤ q) (h : R.find b v p) :
    R.find b v q := by
  obtain ⟨i,l,u⟩ := h
  exact ⟨i,R.up k l,(v i).stronger k u⟩

def forbidden (A : P → Prop) (p : P) := ∀ q, p ≤ q → ¬A q
def fault (a : ι → Option C) (b : α → Option C) (e : ι → α → Value P) (p : P) :=
  ∃ i, R.live p (a i) ∧ forbidden (R.find b (e i)) p

def mismatch (a : ι → Option C) (b : α → Option C) (e : ι → α → Value P) (p : P) :=
  R.fault a b e p ∨ R.fault b a (fun j i => e i j) p

theorem fault_up (k : p ≤ q) (h : R.fault a b e p) : R.fault a b e q := by
  obtain ⟨i,c,l⟩ := h
  exact ⟨i,R.up k c,fun _ y => l _ (trans k y)⟩

theorem mismatch_up (k : p ≤ q) (h : R.mismatch a b e p) : R.mismatch a b e q :=
  h.elim (fun l => .inl (R.fault_up k l)) (fun l => .inr (R.fault_up k l))

def excluded (A : P → Prop) (m : ∀ {p q}, p ≤ q → A p → A q) : Value P where
  holds := forbidden A
  stronger := fun k h _ l => h _ (trans k l)
  regular := by
    intro p h q k a
    obtain ⟨r,l,t⟩ := h q k
    exact t r Order.rfl (m l a)

def eq (R : Basis P C) : Name C → Name C → Value P
  | node _ a x, node _ b y =>
    let v := fun i j => R.eq (x i) (y j)
    excluded (R.mismatch a b v) (fun h => R.mismatch_up h)
termination_by structural w _ => w

def mem (w : Name C) : Name C → Value P
  | node _ b y => Value.close (R.find b (fun j => R.eq w (y j)))

theorem eq_def : (R.eq (node ι a x) (node α b y)).holds p ↔
    forbidden (R.mismatch a b (fun i j => R.eq (x i) (y j))) p := Iff.rfl

theorem mem_def : (R.mem w (node α b y)).holds p ↔
    DenseHere p (R.find b (fun j => R.eq w (y j))) := Iff.rfl

theorem mem_hit (i : α) (h : R.live p (b i)) (k : (R.eq w (y i)).holds p) :
    (R.mem w (node α b y)).holds p :=
  Value.close_intro (fun _ l => R.find_up l ⟨i,h,k⟩)

theorem eq_forward (h : (R.eq (node ι a x) (node α b y)).holds p)
    (i : ι) (k : R.live p (a i)) : (R.mem (x i) (node α b y)).holds p := by
  intro q l
  apply Classical.byContradiction
  intro n
  exact h _ l (.inl ⟨i,R.up l k,fun t r u => n ⟨t,r,u⟩⟩)

end Basis
end
end SymmetricTree
#print axioms SymmetricTree.Basis.eq_def
#print axioms SymmetricTree.Basis.eq_forward
