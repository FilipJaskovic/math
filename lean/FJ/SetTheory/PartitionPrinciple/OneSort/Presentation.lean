import FJ.SetTheory.PartitionPrinciple.OneSort.Inventory
import FJ.SetTheory.PartitionPrinciple.Models.Selection.SelectedModel

/-! Read symmetric names on the one-sort order. The second colour supplies the seed. -/
namespace DiagramStage
open LiftedProbe HorizontalProbe HorizontalWords
open Order (trans)
open DiagramStage.System (endpt root fits source)
noncomputable section
namespace Construction.Plain
open DiagramForcing DiagramSelection LocalClasses
open Ground (Above)
open Setup.Suborder.Frame
open Setup.Suborder
variable [ArraySize] [ClosedRows ArraySize.K] {N : Type 1} {S : Setup ArraySize.K N OneSort} {R : Frame S}


instance instancePlain (S : Setup ArraySize.K N OneSort) : Presentation S where
  space := D
  order _ := inferInstance
  action _ := inferInstance
  ordered _ := inferInstance
  full _ := all
  board := ground
  inhabited := initial
  bound R _ := R.sizeD.via D.saved (fun _ _ => D.ext)
  cover R _ _ := wide R
  merge := by
    intro R t r
    obtain ⟨w,h,l⟩ := joint t r
    exact ⟨w,h,trivial,l⟩
  repeatAt := by
    intro R p _
    obtain ⟨q,b⟩ := extra p
    exact ⟨q,b.below,repeats b⟩
  centre := by
    intro R p _
    obtain ⟨j,h,b⟩ := DiagramForcing.Seed.marked p.full
    have k : p.tile.contains j := let ⟨w,_,_,m⟩ := h; ⟨_,m⟩
    refine ⟨R.lift j (inside p.saved k),b,?_⟩
    intro g l t a u e i w
    exact eqI (DiagramForcing.Seed.determine (g:=g.val) (h:=l.val) (r:=t.tile)
      h a u (congrArg R.forget e) _ w)

end Construction.Plain
end
end DiagramStage
