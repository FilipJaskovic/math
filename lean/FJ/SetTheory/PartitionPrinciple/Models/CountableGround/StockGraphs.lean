import FJ.SetTheory.PartitionPrinciple.Models.CountableGround.StockDigits

/-! One uniform operation for a graph indexed by a specified
subset of the ground indices. -/
namespace CountableGround
open DiagramForcing LocalClasses
open DiagramStage.Construction
open LiftedProbe (Order)
open Closure (Bound)
noncomputable section
variable [DiagramStage.Construction.ArraySize]
universe u v
variable {X : Type u} {Y : Type v} {D I A : Type 1} [Order D]

namespace Event

variable {Z : Type 2}

open SymmetricTree Tree Name
variable {P C ι α : Type 1} [Order P]

namespace Stage
variable {e : State D I} {L : Stage D I P C} {s : ι → Option C} {x : ι → Name C}
  {t : α → Option C} {y : α → Name C} {a b : Name C}
variable {S : Shelf C}
open Shelf


theorem Used.components (u : Used S e (Tree.pair none a b)) (h : Shape C e) :
    Used S e a ∧ Used S e b :=
  ⟨(u.below h (h.bit .hi)).below h (h.bit .lo),
    (u.below h (h.bit .hi)).below h (h.bit .hi)⟩

def graph (U : ι → Prop) (s : ι → Option C) (x y : ι → Name C) :=
  portion U s (fun i => Tree.pair none (x i) (y i))

variable {y : ι → Name C} {U : ι → Prop}

structure Available (U : ι → Prop) (s : ι → Option C)
    (x y : ι → Name C) (e : State D I) : Prop where
  sub : restricts e U
  name : has₁ e (graph U s x y)

theorem available (U : ι → Prop) (s : ι → Option C) (x y : ι → Name C) :
    Possible (Available (D:=D) (I:=I) U s x y) :=
  ((restrictTest U).and (Possible.haveAt₁ (graph U s x y))).map fun _ k => ⟨k.1,k.2⟩

open Material (edge)
open Material.Language (pair_eq)
theorem Reader.edges (h : Reader L S e) (r : Available U s x y e)
    (a : S.old (graph U s x y)) (z w : L.Model S e) :
    edge (h.see (graph U s x y)) z w ↔
      ∃ i, has e i ∧ U i ∧ enabled (L.on e) (s i) ∧ z = h.see (x i) ∧ w = h.see (y i) := by
  have c : Used S e (graph U s x y) := ⟨a,r.name⟩
  have k (i : ι) (u : U i) (b : has e i) :
      h.see (Tree.pair none (x i) (y i)) = Material.Language.pair (h.see (x i)) (h.see (y i)) :=
    have v : Used S e (Tree.pair none (x i) (y i)) := c.below h.shape ((r.sub _ u).mpr b)
    h.two (v.components h.shape).1 (v.components h.shape).2
  refine (h.part r.sub c _).trans ?_
  constructor
  · rintro ⟨i,m,u,t,g⟩
    exact ⟨i,m,u,t,pair_eq (g.trans (k i u m))⟩
  rintro ⟨i,m,u,t,rfl,rfl⟩
  exact ⟨i,m,u,t,(k i u m).symm⟩

open DiagramSelection
variable {G : Type 1} [Group G] [Action G C] {g : G}
omit [ArraySize] in
theorem swapGraph {a : ι → ι}
    (f : ∀ i, U i → U (a i) ∧ s (a i) = Option.map (g • ·) (s i) ∧
      move g (x i) ≈ₜ x (a i) ∧ move g (y i) ≈ₜ y (a i))
    (r : ∀ j, U j → ∃ i, U i ∧ a i = j) :
    move g (graph U s x y) ≈ₜ graph U s x y := by
  have leaf (i : ι) (h : U i) :
      move g (Tree.pair none (x i) (y i)) ≈ₜ Tree.pair none (x (a i)) (y (a i)) := by
    obtain ⟨_,_,b,c⟩ := f _ h
    rw [move_pair]
    exact pair_match b c
  apply matching.mpr
  constructor
  · rintro ⟨i,u⟩
    exact ⟨⟨a i,(f i u).1⟩,(f i u).2.1.symm,leaf i u⟩
  rintro ⟨j,d⟩
  obtain ⟨i,u,rfl⟩ := r j d
  exact ⟨⟨i,u⟩,(f i u).2.1.symm,leaf i u⟩

end Stage
end Event
end
end CountableGround
#print axioms CountableGround.Event.Stage.Reader.edges
#print axioms CountableGround.Event.Stage.swapGraph
