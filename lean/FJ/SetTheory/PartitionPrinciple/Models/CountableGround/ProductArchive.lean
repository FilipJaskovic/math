import FJ.SetTheory.PartitionPrinciple.Models.CountableGround.OriginalComparisons

/-! Registers and conflicts use the original tests. The comparisons
and individual fibre calculations can use a second list of dense
diagram tests associated to the binary array. -/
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
    (T : Shelf (Node D (labels N) κ)) (A : Dictionary) (B : Roster D N)
    {F : labels N → κ → Bool} {d : Cone D}

open Ground (Above FibreInventory)
variable (L₀ : Schedule D (· ≤ ·))
variable {q t : D} {W J J' : Type 1}

def fibresReady (F : labels N → κ → Bool) :=
  ∀ j : labels N, j.1 = true → ∃ E, L₀.tested E ∧
    ∀ q, E q → ∃ (J : Type 1) (Y : FibreInventory (labels N) κ J q),
      Y.Passed F ∧ B.Region Y j ∧
      T.old (Y.first A) ∧ T.old (Y.second A) ∧ T.old (Y.third A)

structure Next (F : labels N → κ → Bool) : Prop where
  pairs : pairsReady Z T A L₀ F
  fibres : fibresReady T A B L₀ F

variable {Z U T A B L₀} {L₁ : Schedule D (· ≤ ·)}

theorem resolve (h : fibresReady T A B L₁ F) (w : L₁.met d.seen) :
    resolved A F d T.old B := by
  intro j b
  obtain ⟨E,k,z⟩ := h j b
  obtain ⟨r,l,m⟩ := w _ k
  obtain ⟨J,Y,p⟩ := z r m
  exact ⟨J,r,Y,l,p⟩

theorem archive (h : Fixed Z U T A B L₀) (f : Function.Injective F)
    (k : Next Z T A B L₁ F) (v : ∃ r, d.seen r) (i : initial d)
    (g : U.met (Z.cone F d).seen) (w : (L₀.plus L₁).met d.seen) :
    Archive A F d T.old B := by
  obtain ⟨x,y⟩ := L₀.both w
  exact ⟨f,v,fun l => x _ (h.covers l),h.unit,h.bool,h.sorts,h.graph,
    register h i v g x,compare k.pairs (observe h.basic i g).1 h.labels v y,
    resolve k.fibres y,trial h.trials h.basic h.labels i v g⟩

end Grid
end
end CountableGround

#print axioms CountableGround.Grid.archive
