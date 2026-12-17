import FJ.SetTheory.PartitionPrinciple.Models.CountableGround.OriginalDemand

/-! The same product filter reads the universal set of labels,
the original parent graph, the registers and all their requests. -/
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

variable (L₀ : Schedule D (· ≤ ·))

def registered :=
  ∀ u, T.old u → ∃ (A' : Dictionary) (E ι G : Type 1)
    (x : ι → Point D N κ) (s : ι → Option (Node D (labels N) κ))
    (Y : Book D N κ E ι G x),
    A' κ = A κ ∧ u = node ι s x ∧ T.old (Y.register A') ∧ oldOrder A' T.old E ∧
    (∀ j, L₀.tested (Y.reached j)) ∧ requested Z U T A' E

structure Fixed : Prop where
  basic : Original Z U T
  labels : hasLabels T A
  unit : constantIn T.old ((A PUnit.{2}).code PUnit.unit)
  bool : ∀ t, constantIn T.old ((A DiagramForcing.Two).code t)
  sorts : ∀ b, T.old (Roster.side A b)
  graph : T.old (B.graph A)
  covers : ∀ j, L₀.tested (B.covers j)
  books : registered Z U T A L₀
  trials : conflictsListed Z U T A

variable {Z U T A B L₀}

theorem register (h : Fixed Z U T A B L₀) (i : initial d)
    (v : ∃ r, d.seen r) (g : U.met (Z.cone F d).seen) (w : L₀.met d.seen) :
    entered A F d T.old := by
  intro u k
  obtain ⟨A',E,ι,G,x,s,Y,c,t,f,r,j,l⟩ := h.books u k
  exact ⟨A',E,ι,G,x,s,Y,c,t,f,r,fun n => w _ (j n),
    search l h.basic (namesOf c h.labels) r i v g⟩

end Grid
end
end CountableGround

#print axioms CountableGround.Grid.register
