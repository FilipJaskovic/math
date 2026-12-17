import FJ.SetTheory.PartitionPrinciple.Models.CountableGround.ClosedHull

/-! The ground used for the finite-fragment argument, with
the code size and row length both the first non-small length.
The hull bounds the size of the dense family it needs to meet. -/

namespace DiagramStage.Construction.Ordinals
open CountableGround SymmetricTree Setup.Families
noncomputable section

abbrev Indices := AboveSize RowLength

def firstSetup : Setup RowLength Indices :=
  setup rows (AboveSize.increase (Pairing.ofCapacity RowLength))

theorem written (L : List Material.Task) :
    let D := firstSetup
    (library D RowLength).Enough (grid D RowLength).basis (grid D RowLength).mark L ∧
    Grid.Fixed (grid D RowLength) (checks D RowLength) (library D RowLength)
      standard (Setup.ParentGraph.roster D) (appearances D) ∧
    Grid.separates (grid D RowLength) (questions D RowLength) ∧
    (programme D RowLength standard (Size.same _)).Written (questions D RowLength) :=
  ⟨enoughForList _ _ _,original _ _ _,differs _ _ large,Grid.Program.written _⟩

end
end DiagramStage.Construction.Ordinals

#print axioms DiagramStage.Construction.Ordinals.written
