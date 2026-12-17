import FJ.SetTheory.PartitionPrinciple.Models.SymmetricNames.MoveCuts

/-! Construct the index for the Power Set name in the ground.
This index is a subset of the power set of the product of two
fixed ground sets. There is no need to bound the ranks of the
symmetric names which give the traces. -/

namespace DiagramStage.Construction
open LiftedProbe (Order)
open HorizontalProbe (Monoid)
open DiagramStage.System (source endpt root)
open DiagramForcing DiagramSelection LocalClasses
open Ground (Above)
noncomputable section

variable {M N κ : Type 1} [Index M] [Capacity M]


open SymmetricTree Tree
namespace Setup
variable {S : Setup M N} {C : Type 1} [Action (permutations N) C]

open ProductName SymmetricTree.Name
namespace Families

def scope (M N : Type 1) [Capacity M] (C : Type 1) [Action (permutations N) C] : Shelf C where
  old := symmetric M (N:=N)
  below h := h.2
  fork u v := bothSym u v


variable {ι α : Type 1} {s : ι → Option (S.Forcing κ)} {x : ι → S.Point κ}
    {t : α → Option (S.Forcing κ)} {y : α → S.Point κ}

def traces (x : ι → S.Point κ) (e : ι → Marked S.ground κ → Prop) :=
  ∃ u : S.Point κ, symmetric M (N:=N) u ∧ e = Shelf.trace (atoms S.ground κ) x u

def sectionOf (s : ι → Option (S.Forcing κ)) (x : ι → S.Point κ)
    (w : Subtype (traces x)) : S.Point κ :=
  Shelf.cut (atoms S.ground κ) mark s x w.val

theorem symmetricCut (h : symmetric M (N:=N) (node ι s x)) (w : Subtype (traces x)) :
    symmetric M (N:=N) (sectionOf s x w) := by
  rcases w with ⟨_,z,k,rfl⟩
  obtain ⟨U,p,a⟩ := fixed_of h
  obtain ⟨V,q,b⟩ := fixed_of k
  constructor
  · refine ⟨_,p.either q,?_⟩
    intro g l
    exact Shelf.trace_moves atoms_move (fun _ _ => rfl)
      (a g (fun i t => l i (.inl t))) (b g (fun i t => l i (.inr t)))
  exact fun j => h.2 j.val.1

theorem bounded (S : Setup M N) (κ : Type 1) :
    (scope M N (S.Forcing κ)).Bounded (atoms S.ground κ) mark := by
  intro ι s x h
  let z := sectionOf s x
  refine ⟨Subtype (traces x),Subtype.val,?_,fun u k => ⟨⟨_,u,k,rfl⟩,rfl⟩⟩
  change symmetric M (N:=N) (Name.all z)
  obtain ⟨U,p,a⟩ := fixed_of h
  refine ⟨⟨U,p,?_⟩,symmetricCut h⟩
  intro g l
  apply matching.mpr
  constructor
  · rintro ⟨_,v,k,rfl⟩
    exact ⟨⟨_,move g v,translated g k,rfl⟩,rfl,
      Shelf.trace_moves atoms_move (fun _ _ => rfl) (a g l) (Eqv.refl _)⟩
  rintro ⟨_,v,k,rfl⟩
  exact ⟨⟨_,move (Inv.inv g) v,translated _ k,rfl⟩,rfl,
    Shelf.trace_moves atoms_move (fun _ _ => rfl) (a g l) (by rw [move_undo])⟩
end Families
end Setup
end
end DiagramStage.Construction
open DiagramStage.Construction.Setup.Families

#print axioms bounded
