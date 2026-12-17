import FJ.SetTheory.PartitionPrinciple.Models.CountableGround.RetainedSeparation

/-! A retained grandchild is still listed in the upper bound
for the union. Separation removes the extra candidates. -/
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


def Upper (S : Shelf C) (x : ι → Name C) (e : State D I) :=
  ∃ (J : Type 1) (y : J → S.Old), Used S e (Name.all (fun j => (y j).val)) ∧
    ∀ i, has e i → ∀ k, has e k → ∃ j, has e j ∧ (y j).val = part (x i) k

theorem upper (k : S.Grand) (h : S.old (node ι s x)) :
    Possible (Upper (D:=D) (I:=I) S x) := by
  obtain ⟨J,y,w,t⟩ := k h
  apply ((Possible.haveAt₁ (Name.all (fun j => (y j).val))).and
    (Possible.each fun i => Possible.each fun u => Possible.choose (t i u))).map
  exact fun _ ⟨r,g⟩ => ⟨J,y,⟨w,r⟩,g⟩

theorem child (h : Shape C e) (u : Used S e a)
    {z : L.Model S e} (l : z ∈ L.showName u) :
    ∃ i : branches a, has e i ∧ ∃ w : Used S e (part a i), z = L.showName w := by
  cases a
  obtain ⟨i,b,_,rfl⟩ := (entries h u).mp l
  exact ⟨i,b,u.below h b,rfl⟩

theorem unions (L : Stage D I P C) (k : S.Grand) :
    Possible (fun e => Material.Separates (L.Model S e) → Material.Unions (L.Model S e)) := by
  have b := liftNode (T:=fun _ _ => Upper (D:=D) (I:=I) S) (S:=S) fun _ _ _ h => upper k h
  apply ((shape C).and b).map
  rintro e ⟨h,t⟩ sep z
  induction z using byNodes h with | g ι s x u =>
  obtain ⟨J,y,w,r⟩ := t _ _ _ u
  let target (z : L.Model S e) := ∃ a, a ∈ L.showName u ∧ z ∈ a
  have q : Material.Formula Material.current target :=
    .ex (.and (.mem Material.Term.last (.param _)) (.mem Material.Term.start.prev .last))
  obtain ⟨v,g⟩ := sep q (L.showName w)
  refine ⟨v,fun z => (g z).trans (and_iff_right_of_imp ?_)⟩
  rintro ⟨a,p,l⟩
  obtain ⟨i,m,_,rfl⟩ := (entries h u).mp p
  obtain ⟨n,d,b,rfl⟩ := child h (u.below h m) l
  obtain ⟨j,c,o⟩ := r _ m _ d
  refine (entries h w).mpr ⟨j,c,trivial,?_⟩
  exact (showSame ..).mpr (by
    change L.value e (part (x i) n) ≈ₜ L.value e (y j).val
    rw [o])

end Stage
end Event
end
end CountableGround
#print axioms CountableGround.Event.Stage.unions
