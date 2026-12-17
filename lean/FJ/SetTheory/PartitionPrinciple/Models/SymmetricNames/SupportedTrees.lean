import FJ.SetTheory.PartitionPrinciple.Models.SymmetricNames.TupleCertificate

/-! In the diagram model each name and each of its descendants
must have a pointwise support of size at most the indexing cardinal.
Translate the finite lists of placements into precisely this bound. -/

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


def smallFix (M : Type 1) {N : Type 1} (x : Name C)
    [Action (permutations N) C] :=
  ∃ U : labels N → Prop, Size M (Subtype U) ∧
    ∀ g, Pins U g → Name.move g x ≈ₜ x

def symmetric (M : Type 1) {N : Type 1} [Action (permutations N) C] : Name C → Prop
  | .node ι a x => smallFix M (N:=N) (node ι a x) ∧ ∀ i, symmetric M (N:=N) (x i)

def union (L : List S.conditions) (i : labels N) := ∃ p ∈ L, p.contains i

theorem union_small (L : List S.conditions) : Size M (Subtype (union L)) := by
  induction L with
  | nil =>
    refine Size.nat.via (fun _ => 0) ?_
    rintro ⟨i,p,h,a⟩
    cases h
  | cons p L h =>
    apply ((S.site p).either h).less
    rintro i ⟨r,k,z⟩
    rcases List.mem_cons.mp k with rfl|u
    · exact .inl z
    exact .inr ⟨r,u,z⟩

theorem compact {x : Name C} (h : Name.Supported (G:=permutations N) S.ground.Fix x) :
    smallFix M (N:=N) x := by
  obtain ⟨L,k⟩ := h
  exact ⟨_,union_small L,fun g e => k g (fun p q i h => e i ⟨p,q,h⟩)⟩

theorem hereditary {x : Name C} (h : Name.HS (G:=permutations N) S.ground.Fix x) :
    symmetric M (N:=N) x := by
  induction x with
  | node ι g u ih => exact ⟨compact (S:=S) h.1,fun i => ih i (h.2 i)⟩

theorem supportsTyped (A : Dictionary) (u : Form) {x : u.Raw C}
    (h : u.HS (G:=permutations N) S.ground.Fix x) :
    symmetric M (N:=N) (A.name u x) :=
  hereditary (S:=S) (A.inherits _ _ h)

end Setup
end
end DiagramStage.Construction
#print axioms DiagramStage.Construction.Setup.supportsTyped
