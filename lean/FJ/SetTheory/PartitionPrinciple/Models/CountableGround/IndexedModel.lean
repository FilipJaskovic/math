import FJ.SetTheory.PartitionPrinciple.Models.CountableGround.IndexedRegisters

/-! After the array calculation, comparisons for pairs of
original indices suffice. At this stage the order, indices and
ledgers stay fixed, with only a diagram filter still to construct. -/
namespace CountableGround
open DiagramForcing LocalClasses
open LiftedProbe (Order)
open HorizontalSuffix (Thin)
noncomputable section
variable {D I κ P K : Type 1}

open ProductName SymmetricTree
variable [Order D] [Order P]

open DiagramStage.Construction.Setup Material.Evidence
open Tree Name
namespace Grid
variable {N : Type 1} (Z : Grid D (labels N) κ P K) (U : Schedule P (· ≤ ·))
    (A : Dictionary) (B : Roster D N)
    {F : labels N → κ → Bool} {d : Cone D}

open Ground (Above FibreInventory)
variable (L₀ : Schedule D (· ≤ ·))
variable {q t : D} {W J J' : Type 1}

variable {X : Type 1} (C : Catalogue (Node D (labels N) κ) X)

structure Later (F : labels N → κ → Bool) : Prop where
  entries : ∀ a b, ∃ E, L₀.tested E ∧ ∀ t, E t →
    listed Z C.shelf A L₀ F (C.tree a) (C.tree b) t
  parents : fibresReady C.shelf A B L₀ F
  projections : ∀ Y, U.tested Y → L₀.tested (Z.available F Y)

variable {Z U C L₀ A B}
variable {x y v w : Point D N κ}

theorem Describes.same {T : Shelf (Node D (labels N) κ)}
    {Y : Inventory (labels N) κ W P J J' q t}
    (h : Describes Z T A x y Y) (l : v ≈ₜ x) (r : w ≈ₜ y) :
    Describes Z T A v w Y := by
  refine ⟨h.uses,?_,?_,h.wide,h.alphabet,h.terms⟩
  · intro i p
    rw [Z.basis.memSame (Eqv.refl _) l]
    exact h.domain _ _
  intro i j p
  rw [Z.basis.memSame (Eqv.refl _) r]
  exact h.relates _ _ _

theorem Later.next (h : Later Z U A B L₀ C F) : Next Z C.shelf A B L₀ F := by
  refine ⟨?_,h.parents⟩
  rintro x y ⟨a,l⟩ ⟨b,r⟩
  obtain ⟨E,k,f⟩ := h.entries a b
  refine ⟨E,k,?_⟩
  intro z w
  obtain ⟨W,J,J',q,Y,H,S,p,v,e⟩ := f z w
  exact ⟨W,J,J',q,Y,H,S,p.same l r,v,e⟩

theorem twoStages {L : List Material.Task} {L₀ L₁ : Tests D (· ≤ ·)}
    (u : C.Closed Z.basis Z.mark L)
    (h : Prior Z U A B L₀.toSchedule C) (a : Function.Injective F)
    (w : Later Z U A B L₁.toSchedule C F) : realizes L :=
  fromRecord L₁ u.enough h.fixed a w.next w.projections

end Grid
end
end CountableGround

#print axioms CountableGround.Grid.twoStages
