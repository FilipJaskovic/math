import FJ.SetTheory.PartitionPrinciple.Models.Consequences.SequenceGraphs

/-! Identify the index labels with the model's von Neumann naturals by an internal bijection. -/
namespace DiagramStage.Construction
open LiftedProbe (Order)
open HorizontalProbe (Monoid)
open DiagramStage.System (source endpt root)
open DiagramForcing DiagramSelection LocalClasses
open Ground (Above)
noncomputable section

variable [ArraySize] {μ N : Type 1} [DiagramStage.Index μ] [Columns μ]

open CountableGround.Closure
namespace Setup
variable {S : Setup μ N}
namespace Suborder

namespace Frame
variable {R : Frame S}


open CountableGround Event SymmetricTree Tree Name Event.Stage
open ProductName SymmetricTree.Stock
variable {e : State R.D R.I} {p q : R.D} {i j : R.I}



namespace Stream
open Shelf Material.Cardinals Material
open Material.Language (pair pair_eq)

def enumeration (R : Frame S) : R.Point :=
  Name.all fun i : Index => Tree.pair none (constant (number i.down)) (digit i)

theorem enumerationOld (R : Frame S) : R.names.old (enumeration R) := by
  constructor
  · refine ⟨[],fun g _ => Tree.same (fun i : Index => ?_)⟩
    change move g (Tree.pair none (constant (number i.down)) (digit i)) ≈ₜ _
    rw [move_pair]
    exact pair_match (move_constant _ _) (move_constant _ _)
  exact fun _ => HS_pair _ (HS_constant _ _) (HS_constant _ _)

def naturals (h : Good R e) := h.read.see (constant omega)
def numeral (h : Good R e) (n : Nat) := h.read.see (constant (number n))

structure Standard (R : Frame S) (e : State R.D R.I) : Prop extends Ready R e where
  list : has₁ e (constant (C:=R.C) omega)
  graph : has₁ e (enumeration R)
  small : ∀ n, ∀ i : Fin n, has e (ULift.up.{1} i)

theorem standard (R : Frame S) : Possible (Standard R) := by
  have b := Possible.all (D:=R.D) (I:=R.I) (Size.same Nat) fun n =>
    Possible.all (A:=Fin n) ⟨Fin.val,fun _ _ t => Fin.ext t⟩ fun i => Possible.haveAt (ULift.up.{1} i)
  apply ((ready R).and ((Possible.haveAt₁ (constant (C:=R.C) omega)).and
    ((Possible.haveAt₁ (enumeration R)).and b))).map
  exact fun _ ⟨a,c,d,g⟩ => ⟨a,c,d,g⟩

namespace Standard
variable (a : Standard R e) (h : Good R e)
include a

theorem omegaUsed : Used R.names e (constant omega) := ⟨HS_constant _ _,a.list⟩

include h in
theorem numUsed (n : Nat) : Used R.names e (constant (number n)) :=
  a.omegaUsed.below h.read.shape (a.keep ⟨n⟩)

theorem numeralMem (n : Nat) (z : R.V e) :
    z ∈ numeral h n ↔ ∃ i, i < n ∧ z = numeral h i := by
  unfold numeral
  rw [h.read.atName (a.numUsed h n),Event.Stage.digits h.read.shape n (a.small n) _ (a.numUsed h)]
  exact exists_congr fun i => by rw [h.read.atName (a.numUsed h i)]

theorem numInj : Function.Injective (numeral h) := by
  have neq {n m : Nat} (d : n < m) : numeral h n ≠ numeral h m := by
    intro t
    have b := (a.numeralMem h m _).mpr ⟨n,d,rfl⟩
    rw [t] at b
    exact Reader.noLoop _ b
  intro n m k
  exact Nat.le_antisymm (Nat.le_of_not_gt fun t => neq t k.symm)
    (Nat.le_of_not_gt fun t => neq t k)

theorem numberMem (z : R.V e) : z ∈ naturals h ↔ ∃ n, z = numeral h n := by
  refine (h.read.list a.omegaUsed z).trans ?_
  exact ⟨fun ⟨i,_,k⟩ => ⟨i.down,k⟩,fun ⟨n,k⟩ => ⟨⟨n⟩,a.keep _,k⟩⟩

theorem omegaModel : Omega (naturals h) :=
  ⟨numeral h,a.numInj h,a.numberMem h,a.numeralMem h⟩

theorem enumMem (z : R.V e) :
    z ∈ h.read.see (enumeration R) ↔
      ∃ n, z = pair (numeral h n) (h.read.num (ULift.up.{1} n)) := by
  refine (h.read.list ⟨enumerationOld R,a.graph⟩ z).trans ?_
  constructor
  · rintro ⟨⟨n⟩,k,rfl⟩
    exact ⟨n,h.read.two (a.numUsed h n) (h.read.tag a.nums.toDigits k)⟩
  rintro ⟨n,rfl⟩
  exact ⟨⟨n⟩,a.keep _,(h.read.two (a.numUsed h n)
    (h.read.tag a.nums.toDigits (a.keep ⟨n⟩))).symm⟩

theorem equalIndices [Material.Sets (R.V e)] : naturals h ≈ₛ domain h := by
  let g := h.read.see (enumeration R)
  have t (x y) : edge g x y ↔ ∃ n, x = numeral h n ∧ y = h.read.num (ULift.up.{1} n) := by
    refine (a.enumMem h (pair x y)).trans ?_
    exact exists_congr fun _ => ⟨pair_eq,fun ⟨p,q⟩ => by rw [p,q]⟩
  have b (i : Stream.Index) (k : Nat) (y : h.read.num i = h.read.num (ULift.up.{1} k)) :
      i.down = k := congrArg ULift.down (h.read.num_inj a.nums.toDigits (a.keep i) (a.keep _) y)
  refine ofBij ⟨g,?_,⟨⟨?_,?_,?_⟩,?_⟩,?_⟩
  · intro z l
    obtain ⟨n,rfl⟩ := (a.enumMem h z).mp l
    exact product.mpr ⟨(a.numberMem h _).mpr ⟨n,rfl⟩,
      (a.mem_domain h _).mpr ⟨_,rfl⟩⟩
  · intro x
    constructor
    · intro u
      obtain ⟨n,rfl⟩ := (a.numberMem h x).mp u
      exact ⟨_,(t ..).mpr ⟨n,rfl,rfl⟩⟩
    rintro ⟨y,l⟩
    obtain ⟨n,rfl,_⟩ := (t ..).mp l
    exact (a.numberMem h _).mpr ⟨n,rfl⟩
  · intro x y k
    obtain ⟨n,_,rfl⟩ := (t ..).mp k
    exact (a.mem_domain h _).mpr ⟨_,rfl⟩
  · intro x y z l v
    obtain ⟨n,rfl,rfl⟩ := (t ..).mp l
    obtain ⟨m,d,rfl⟩ := (t ..).mp v
    rw [a.numInj h d]
  · intro x y z l v
    obtain ⟨n,rfl,rfl⟩ := (t ..).mp l
    obtain ⟨m,rfl,d⟩ := (t ..).mp v
    exact congrArg (numeral h) (b _ m d)
  intro y k
  obtain ⟨⟨n⟩,rfl⟩ := (a.mem_domain h _).mp k
  exact ⟨_,(t ..).mpr ⟨n,rfl,rfl⟩⟩

end Standard
end Stream

end Frame
end Suborder
end Setup
end
end DiagramStage.Construction
