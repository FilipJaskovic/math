import FJ.SetTheory.PartitionPrinciple.Models.SymmetricNames.GroundCertificate

/-! Closure checks for arbitrary names, including names of completely
unrestricted rank. Every bound uses the ground support ideal. -/
namespace SymmetricTree
open DiagramSelection
noncomputable section
open Tree
namespace Name
variable {C G D : Type 1} [Group G] [Action G C]

theorem move_same {g : G} {x y : Name C} (h : x ≈ₜ y) :
    move g x ≈ₜ move g y := map_eq _ h

theorem move_one (x : Name C) : move (1 : G) x = x := by
  induction x with
  | node ι e u ih =>
    unfold move
    rw [map]
    congr 1
    · funext i
      cases e i <;> simp only [Option.map,Action.ident]
    exact funext ih

theorem move_mul (g h : G) (x : Name C) :
    move (g*h) x = move g (move h x) := by
  induction x with
  | node ι e u ih =>
    unfold move
    rw [map,map,map]
    congr 1
    · funext i
      cases e i <;> simp only [Option.map,Action.compose]
    exact funext ih

theorem move_undo (g : G) (x : Name C) :
    move g (move (Inv.inv g) x) = x := by
  rw [← move_mul,Group.right_inv,move_one]

theorem move_by (g h : G) {x : Name C} (k : move (Inv.inv g * h) x ≈ₜ x) :
    move h x ≈ₜ move g x := by
  rw [move_mul] at k
  have u := move_same (g:=g) k
  rwa [move_undo] at u

end Name
end
end SymmetricTree

namespace DiagramStage.Construction
open LiftedProbe (Order)
open HorizontalProbe (Monoid)
open DiagramStage.System (source endpt root)
open DiagramForcing DiagramSelection LocalClasses
open Ground (Above)
noncomputable section

variable {M N : Type 1}


open SymmetricTree Tree
namespace Setup
variable {C : Type 1} [Action (permutations N) C]

open SymmetricTree.Name

variable {x y : Name C} {U : labels N → Prop}
theorem fixed_of (h : symmetric M (N:=N) x) : smallFix M (N:=N) x := by
  cases x
  exact h.1

theorem transport (g : permutations N) (h : smallFix M (N:=N) x) :
    smallFix M (N:=N) (move g x) := by
  obtain ⟨U,s,l⟩ := h
  refine ⟨carry g U,movedSize g s,?_⟩
  intro a k
  rw [← move_mul]
  exact move_by _ _ (l _ (by rw [← Group.assoc]; exact conjugate.mp k))

theorem translated (g : permutations N) (h : symmetric M (N:=N) x) :
    symmetric M (N:=N) (move g x) := by
  induction x with
  | node ι a u ih =>
    exact ⟨transport g (fixed_of h),fun i => ih i (h.2 i)⟩

variable [Capacity M]

theorem emptyBound : Size M (Subtype (fun _ : labels N => False)) :=
  Size.nat.via (fun _ => 0) (fun a => a.property.elim)

theorem trivialFix (h : ∀ g : permutations N, move g x ≈ₜ x) :
    smallFix M (N:=N) x := ⟨_,emptyBound,fun g _ => h g⟩

theorem constantSym (x : Pure) : symmetric M (N:=N) (constant (C:=C) x) := by
  induction x with
  | node ι a u ih => exact ⟨trivialFix (fun g => move_constant g (node ι a u)),ih⟩

theorem bothSym (h : symmetric M (N:=N) x) (k : symmetric M (N:=N) y) :
    symmetric M (N:=N) (both none x y) := by
  obtain ⟨U,s,l⟩ := fixed_of h
  obtain ⟨V,t,f⟩ := fixed_of k
  constructor
  · refine ⟨_,s.either t,?_⟩
    intro g m
    change move g (both none x y) ≈ₜ both none x y
    unfold move
    rw [map_both]
    exact both_match (l g (fun i h => m i (.inl h))) (f g (fun i h => m i (.inr h)))
  intro i
  cases i
  · exact h
  exact k

theorem pairSym (h : symmetric M (N:=N) x) (k : symmetric M (N:=N) y) :
    symmetric M (N:=N) (pair none x y) :=
  bothSym (bothSym h h) (bothSym h k)

end Setup
end
end DiagramStage.Construction
open DiagramStage.Construction.Setup
#print axioms translated
#print axioms pairSym
