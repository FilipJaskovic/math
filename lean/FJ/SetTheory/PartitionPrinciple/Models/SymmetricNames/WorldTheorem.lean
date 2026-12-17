import FJ.SetTheory.PartitionPrinciple.Forcing.Ground.FormulaSupport

/-! A single stock of original names. The conditions for the
atomic basis, the ground closure checks, and the comparison
records use the same interpretation. The conclusion quantifies
over the sets represented by this stock. -/
namespace SymmetricTree
open Tree Name
noncomputable section
variable {C : Type 1}
namespace Shelf
variable {S : Shelf C} {on : C → Prop}

open DiagramForcing LocalClasses ProductName
open LiftedProbe (Order)
open DiagramStage.Construction.Setup
open Material.Evidence
variable {D N κ P : Type 1} [Order D] [Order P]
  {A : Dictionary} {F : labels N → κ → Bool} {d : Cone D}
  {T : Shelf (Node D (labels N) κ)} {R : Basis P (Node D (labels N) κ)}
  {m : P → Node D (labels N) κ} {g : Cone P} {B : Roster D N}

theorem comparison (k : T.Closed R m)
    (a : T.Observed R m g (ProductName.on F d)) (e : Ask.decided T R g)
    (z : Archive A F d T.old B) :
    ∃ _s : Material.Sets (T.World (ProductName.on F d)),
      Material.PP (T.World (ProductName.on F d)) ∧ ¬Material.FB (T.World (ProductName.on F d)) := by
  obtain ⟨⟨p⟩,⟨s⟩⟩ := structureAt a e k
  letI := p
  letI := s
  exact ⟨s,(realize F d T).result (fun _ _ => Classical.em _) z⟩

end Shelf
end
end SymmetricTree

#print axioms SymmetricTree.Shelf.comparison
