import FJ.SetTheory.PartitionPrinciple.Models.CountableGround.RetainedPower
import FJ.SetTheory.PartitionPrinciple.Models.CountableGround.RetainedCollection
import FJ.SetTheory.PartitionPrinciple.Models.CountableGround.RetainedUnion

/-! ZF for the one interpretation, including Collection and partial
Replacement, using the indicated closure properties of the stock. -/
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


theorem digits (h : Shape C e) (n : Nat) (a : ∀ i : Fin n, has e (ULift.up.{1} i))
    (u : Used S e (constant (number n))) (f : ∀ i, Used S e (constant (number i)))
    {z : L.Model S e} :
    z ∈ L.showName u ↔ ∃ i, i < n ∧ z = L.showName (f i) := by
  generalize g : number n = b at u
  have w : b = node (ULift.{1} (Fin n)) (fun _ => PUnit.unit) (fun i => number i.down.val) :=
    g.symm.trans (number.eq_1 n)
  clear g
  subst b
  refine (entries h u).trans ?_
  constructor
  · rintro ⟨i,_,_,t⟩
    exact ⟨i.down.val,i.down.isLt,t⟩
  rintro ⟨i,k,t⟩
  exact ⟨⟨⟨i,k⟩⟩,a _,trivial,t⟩

theorem infinity (L : Stage D I P C) (k : S.old (constant omega)) :
    Possible (fun e => Material.Infinity (L.Model S e)) := by
  have b := Possible.all (D:=D) (I:=I) (Size.same Nat) fun n =>
    (Possible.haveAt (ULift.up.{1} n)).and
      (Possible.all (A:=Fin n) ⟨Fin.val,fun _ _ t => Fin.ext t⟩ fun i => Possible.haveAt (ULift.up.{1} i))
  apply ((shape C).and ((Possible.haveAt₁ (constant (C:=C) omega)).and b)).map
  rintro e ⟨h,a,c⟩
  have u : Used S e (constant omega) := ⟨k,a⟩
  have f : ∀ i, Used S e (constant (number i)) := fun i => u.below h (c i).1
  have mem (i : Nat) : L.showName (f i) ∈ L.showName u :=
    (entries h u).mpr ⟨⟨i⟩,(c i).1,trivial,rfl⟩
  refine ⟨L.showName u,⟨_,mem 0,?_⟩,?_⟩
  · intro z k
    obtain ⟨i,l,_⟩ := (digits h 0 (c 0).2 (f 0) f).mp k
    exact Nat.not_lt_zero i l
  intro x g
  obtain ⟨⟨n⟩,_,_,rfl⟩ := (entries h u).mp g
  refine ⟨_,mem (n+1),fun z => ?_⟩
  change z ∈ L.showName (f (n+1)) ↔ z ∈ L.showName (f n) ∨ z = L.showName (f n)
  rw [digits h _ (c _).2 _ f,digits h _ (c _).2 _ f]
  constructor
  · rintro ⟨i,l,t⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with m|rfl
    · exact .inl ⟨i,m,t⟩
    exact .inr t
  rintro (⟨i,l,t⟩|r)
  · exact ⟨i,Nat.lt_succ_of_lt l,t⟩
  exact ⟨n,Nat.lt_succ_self n,r⟩

@[instance_reducible] def pairs (u : Material.Unions (L.Model S e)) :
    Material.Pairing (L.Model S e) where
  two := two
  mem := hasTwo _ _ _
  eq _ _ := rfl
  merge := by
    intro a b
    obtain ⟨v,h⟩ := u (two a b)
    exact ⟨v,fun z k => (h z).mpr ⟨a,(hasTwo ..).mpr (.inl rfl),k⟩,
      fun z k => (h z).mpr ⟨b,(hasTwo ..).mpr (.inr rfl),k⟩⟩

theorem zf (L : Stage D I P C) (k : S.Adequate L.basis L.mark) :
    Possible (fun e => Material.ZF (L.Model S e) ∧ Nonempty (Material.Pairing (L.Model S e)) ∧
      Nonempty (Material.Sets (L.Model S e))) := by
  apply ((L.infinity k.count).and ((L.separates k.selects).and ((L.collects k.witnesses).and
    ((L.unions k.grand).and (L.powers k.powers))))).map
  rintro e ⟨i,s,c,g,p⟩
  have u := g s
  letI m := pairs u
  have inf := i
  obtain ⟨_,⟨z,_,b⟩,_⟩ := i
  exact ⟨⟨Shelf.ext,⟨z,b⟩,fun x y => ⟨two x y,hasTwo x y⟩,u,p,inf,regular _ _,s,c,
    Material.replace s c⟩,⟨m⟩,Material.operations p s Shelf.ext⟩

end Stage
end Event
end
end CountableGround
#print axioms CountableGround.Event.Stage.zf
