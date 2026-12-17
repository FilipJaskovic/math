import FJ.SetTheory.PartitionPrinciple.Models.CountableGround.RetainedTruth
import FJ.SetTheory.PartitionPrinciple.Models.SymmetricNames.WorldFragment

/-! The pure formula has exactly the same syntax before and after restriction.
In particular its forcing value in the full stock of names is fixed before
any selection of parameters or conditions. -/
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
variable {n : Nat}



theorem pureTruth (h : Calm L S e) (q : Material.Matrix n) :
    has₁ e (S.query q) ∧ ∀ v, ∀ l : selected e v,
      L.finds e ((S.query q).force L.basis v) ↔ q.eval (L.present l) := by
  induction q with
  | mem i j =>
    refine ⟨(h.symbols _).mem _ _ ((h.symbols _).var i) ((h.symbols _).var j),?_⟩
    intro v l
    exact h.mem _ _ (l i) (l j)
  | eq i j =>
    refine ⟨(h.symbols _).eq _ _ ((h.symbols _).var i) ((h.symbols _).var j),?_⟩
    intro v l
    exact (h.eq _ _ (l i) (l j)).trans (showSame
      (L:=L) (S:=S) (e:=e) ⟨(v i).property,l i⟩ ⟨(v j).property,l j⟩).symm
  | both a b i j =>
    refine ⟨(h.symbols _).both _ _ i.1 j.1,?_⟩
    intro v l
    rw [Material.Matrix.eval,← i.2 v l,← j.2 v l]
    constructor
    · rintro ⟨p,t,c,d⟩
      exact ⟨⟨p,t,c⟩,⟨p,t,d⟩⟩
    rintro ⟨⟨p,t,c⟩,⟨q,r,d⟩⟩
    obtain ⟨w,s,m,k⟩ := (L.filter e).common _ _ t r
    exact ⟨w,s,(S.query a).up m c,(S.query b).up k d⟩
  | neg a i =>
    refine ⟨(h.symbols _).neg _ i.1,?_⟩
    intro v l
    rw [Material.Matrix.eval,← i.2 v l]
    exact h.neg _ i.1 _ l
  | ex a i =>
    refine ⟨(h.symbols _).ex _ i.1,?_⟩
    intro v l
    rw [Material.Matrix.eval]
    constructor
    · intro w
      obtain ⟨x,r,k⟩ := h.witness _ i.1 v l w
      have u : Used S e x.val := ⟨x.property,r⟩
      have z := (i.2 _ (l.push r)).mp k
      rw [L.presentPush l u] at z
      exact ⟨_,z⟩
    rintro ⟨z,k⟩
    obtain ⟨x,u,rfl⟩ := L.full h.shape z
    rw [← L.presentPush l u] at k
    obtain ⟨p,b,d⟩ := (i.2 _ (l.push (a:=⟨x,u.old⟩) u.active)).mpr k
    exact ⟨p,b,⟨x,u.old⟩,d⟩

end Stage
end Event
end
end CountableGround
#print axioms CountableGround.Event.Stage.pureTruth
