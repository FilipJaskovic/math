import FJ.SetTheory.PartitionPrinciple.Models.CountableGround.FiniteCan
import FJ.SetTheory.PartitionPrinciple.Models.CountableGround.FirstArray

/-! A countable set of retained objects, diagram conditions and
tests. The cone can use just the retained diagram conditions, even
though the tests were dense on the original order. -/
namespace CountableGround
open DiagramForcing LocalClasses
open DiagramStage.Construction
open LiftedProbe (Order)
open Closure (Bound)
noncomputable section
universe u v
variable {X : Type u} {Y : Type v} {D I A : Type 1} [Order D]

namespace Event

abbrev Slot (D : Type 1) (p : X → Prop) :=
  Subtype p ⊕ D ⊕ (D → Prop)

variable {p : X → Prop} {s : Slot D p → Prop}
def kept (s : Slot D p → Prop) (x : X) := ∃ t, s (.inl ⟨x,t⟩)

def dense (E : D → Prop) := ∀ r, ∃ t, r ≤ t ∧ E t

structure Along (s : Slot D p → Prop) (d : Cone D) : Prop where
  used : ∃ r, d.seen r
  included : ∀ r, d.seen r → s (.inr (.inl r))
  reaches : ∀ E, s (.inr (.inr E)) → dense E → ∃ r, d.seen r ∧ E r

def extendible (r₀ : D) (s : Slot D p → Prop) :=
  s (.inr (.inl r₀)) ∧
    ∀ E, s (.inr (.inr E)) → dense E → ∀ r, s (.inr (.inl r)) →
      ∃ t, r ≤ t ∧ E t ∧ s (.inr (.inl t))

theorem prepare (p : X → Prop) (r₀ : D) :
    Finite.Can (extendible (p:=p) r₀) := by
  have g := Finite.Can.get (Sum.inr (Sum.inl r₀) : Slot D p)
  refine g.and ?_
  refine Finite.Can.key (fun E => (Sum.inr (Sum.inr E) : Slot D p))
    (fun _ _ e => Sum.inr.inj (Sum.inr.inj e)) (fun E => .given (fun h => ?_))
  refine Finite.Can.key (fun r => (Sum.inr (Sum.inl r) : Slot D p))
    (fun _ _ e => Sum.inl.inj (Sum.inr.inj e)) (fun r => ?_)
  obtain ⟨t,l,v⟩ := h r
  exact (Finite.Can.get _).usingRule fun _ e => ⟨t,l,v,e⟩

theorem later (c : Nat → D) (h : ∀ n, c n ≤ c (n+1)) {i j} (l : i ≤ j) :
    c i ≤ c j := by
  induction l with
  | refl => exact Order.rfl
  | step _ a => exact Order.trans a (h _)

theorem cone {r₀ : D} (b : Bound Nat (Subtype s)) (e : extendible r₀ s) :
    ∃ d, Along s d ∧ d.seen r₀ := by
  classical
  obtain ⟨f,t⟩ := b
  obtain ⟨x,h⟩ := e
  let K := {r : D // s (.inr (.inl r))}
  have step (n : Nat) (r : K) : ∃ z : K, r.val ≤ z.val ∧
      ∀ E (k : s (.inr (.inr E))), dense E → f ⟨_,k⟩ = n → E z.val := by
    by_cases g : ∃ E, ∃ k : s (.inr (.inr E)), dense E ∧ f ⟨_,k⟩ = n
    · obtain ⟨E,k,u,v⟩ := g
      obtain ⟨z,a,l,w⟩ := h E k u _ r.property
      refine ⟨⟨z,w⟩,a,?_⟩
      intro L m _ q
      have y : L = E := Sum.inr.inj (Sum.inr.inj (congrArg Subtype.val (t (q.trans v.symm))))
      exact y.symm ▸ l
    exact ⟨r,Order.rfl,fun E k u v => (g ⟨E,k,u,v⟩).elim⟩
  let v : Nat → K := Nat.rec ⟨r₀,x⟩ (fun n r => Classical.choose (step n r))
  have inc : ∀ n, (v n).val ≤ (v (n+1)).val :=
    fun n => (Classical.choose_spec (step n (v n))).1
  let d : Cone D := {
    seen := fun r => ∃ n, (v n).val = r
    common := by
      rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
      exact ⟨_,⟨max i j,rfl⟩,later _ inc (Nat.le_max_left ..),later _ inc (Nat.le_max_right ..)⟩ }
  refine ⟨d,⟨⟨_,0,rfl⟩,?_,?_⟩,0,rfl⟩
  · rintro _ ⟨n,rfl⟩
    exact (v n).property
  intro E k u
  let n := f ⟨_,k⟩
  exact ⟨_,⟨n+1,rfl⟩,(Classical.choose_spec (step n (v n))).2 _ k u rfl⟩

end Event
end
end CountableGround
#print axioms CountableGround.Event.cone
