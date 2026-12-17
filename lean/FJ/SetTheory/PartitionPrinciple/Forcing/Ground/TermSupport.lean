import FJ.SetTheory.PartitionPrinciple.Forcing.Ground.PowerGround
import FJ.SetTheory.PartitionPrinciple.Models.SymmetricNames.WorldTruth

/-! Support for the evaluation of a term, relative to the
assigned variable values. Only the constants in a term contribute
to its support. -/

namespace DiagramStage.Construction
open LiftedProbe (Order)
open HorizontalProbe (Monoid)
open DiagramStage.System (source endpt root)
open DiagramForcing DiagramSelection LocalClasses
open Ground (Above)
noncomputable section

variable {M N κ : Type 1} [Capacity M]


open SymmetricTree Tree
namespace Setup
variable {C : Type 1} [Action (permutations N) C]

open ProductName SymmetricTree.Name
namespace Families

open SymmetricTree.Shelf (Old Expr Ask push)
variable {n : Nat}

def guards (M : Type 1) (f : permutations N → Prop) :=
  ∃ U : labels N → Prop, Size M (Subtype U) ∧ ∀ g, Pins U g → f g

theorem guardBoth {X Y Z : permutations N → Prop}
    (a : guards M X) (b : guards M Y) (h : ∀ g, X g → Y g → Z g) : guards M Z := by
  obtain ⟨U,s,u⟩ := a
  obtain ⟨V,t,v⟩ := b
  exact ⟨_,s.either t,fun g k => h g (u g (fun i r => k i (.inl r)))
    (v g (fun i r => k i (.inr r)))⟩

def related (g : permutations N)
    (v w : Fin n → (scope M N C).Old) :=
  ∀ i, move g (v i).val ≈ₜ (w i).val

theorem more {g : permutations N} {v w : Fin n → (scope M N C).Old}
    (h : related g v w) {x y : (scope M N C).Old}
    (e : move g x.val ≈ₜ y.val) :
    related g (push v x) (push w y) := by
  intro i
  cases i using Fin.cases with
  | zero => exact e
  | succ i => simpa only [push,Fin.cases_succ] using h i

def accepts (a : Expr (scope M N C) n) (g : permutations N) :=
  ∀ v w, related g v w → move g (a.name v).val ≈ₜ (a.name w).val

theorem termGuards (a : Expr (scope M N C) n) : guards M (accepts a) := by
  induction a with
  | lit u =>
    obtain ⟨V,v,k⟩ := fixed_of u.property
    exact ⟨V,v,fun g h _ _ _ => k g h⟩
  | var i => exact ⟨_,emptyBound,fun _ _ _ _ k => k i⟩
  | tuple x y a b =>
    apply guardBoth a b
    intro g j k v w h
    change move g (Tree.pair none (x.name v).val (y.name v).val) ≈ₜ
      Tree.pair none (x.name w).val (y.name w).val
    rw [move_pair]
    exact pair_match (j v w h) (k v w h)

end Families
end Setup
end
end DiagramStage.Construction
open DiagramStage.Construction.Setup.Families

#print axioms termGuards
