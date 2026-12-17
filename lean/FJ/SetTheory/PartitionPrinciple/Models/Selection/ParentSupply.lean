import FJ.SetTheory.PartitionPrinciple.Models.Selection.SelectedWidth

/-! A single placement fixes one parent for every diagram position.
The spare horizontal positions are available at every level. -/
namespace DiagramStage.Construction.Setup.Suborder.Frame
open DiagramForcing
noncomputable section
variable {M N : Type 1} [Index M] [Capacity M] {S : Setup M N} {R : Frame S}

theorem parentSupply (p : R.D) :
    ∃ f : M → R.I, Function.Injective f ∧ ∀ i, (f i).1 = true ∧ R.ground.has p (f i) := by
  let u := S.D.spare.free true
  have ok (i : M) : Point.openAt p.val.level (u i) := by
    have t : Point.color (u i) = true := S.D.spare.typed true i
    cases h : u i with
    | inl => trivial
    | inr => rw [h] at t; cases t
  have g (i : M) := (p.val.positions _).mp (ok i)
  let l (i : M) := Classical.choose_spec (g i)
  let f (i : M) := R.lift _ (inside p ⟨_,l i⟩)
  refine ⟨f,?_,fun i => ⟨(p.val.typed (l i)).trans (S.D.spare.typed true i),_,l i⟩⟩
  intro i j e
  have r : Classical.choose (g i) = Classical.choose (g j) := congrArg R.forget e
  exact S.D.spare.injects (p.val.faithful (r ▸ l i) (l j))

end
end DiagramStage.Construction.Setup.Suborder.Frame

#print axioms DiagramStage.Construction.Setup.Suborder.Frame.parentSupply
