import FJ.SetTheory.PartitionPrinciple.Models.Selection.SelectedFibre
import FJ.SetTheory.PartitionPrinciple.Forcing.Seed

/-! The symmetric name interpretation and the seed calculation apply both
to the full placement order and to its one-sort version. The centre of a
full placement determines all the labels of two compatible translates. -/
namespace DiagramStage.Construction
open LiftedProbe (Order)
open HorizontalProbe (Monoid)
open DiagramStage.System (source endpt root)
open DiagramForcing DiagramSelection LocalClasses
open Ground (Above)
noncomputable section

variable {M N : Type 1} [Index M] [Capacity M]

open CountableGround.Closure
namespace Setup
variable {spec : Stage M → Prop} {S : Setup M N spec}
namespace Suborder
namespace Frame

open Ground
class Presentation (S : Setup M N spec) where
  space : Frame S → Type 1
  order (R : Frame S) : Order (space R)
  action (R : Frame S) : Action R.G (space R)
  ordered (R : Frame S) : @OrderedAction R.G (space R) _ (order R) (action R)
  full (R : Frame S) : space R → Prop
  board (R : Frame S) : @Ground (space R) R.I R.G (order R) _ _ (action R) (ordered R)
  inhabited (R : Frame S) : Nonempty (space R)
  bound (R : Frame S) [SmallFrame R] : Size M (space R)
  cover (R : Frame S) {κ : Type 1} [FitsRows M κ] : (board R).Wide κ (full R)
  merge {R : Frame S} (t r : space R) : ∃ w, @LE.le _ (order R).toLE t w ∧ full R w ∧
    ∀ i, (board R).has r i → (board R).has w i
  repeatAt {R : Frame S} {p : space R} : full R p → ∃ q, @LE.le _ (order R).toLE p q ∧
    Repeats (board R) M p q (full R)
  centre {R : Frame S} {p : space R} : full R p → ∃ j : R.I, j.1 = false ∧
    ∀ (g h : R.G) (t : space R), @LE.le _ (order R).toLE ((action R).smul g p) t →
      @LE.le _ (order R).toLE ((action R).smul h p) t →
      g • j = h • j → ∀ i, (board R).has p i → g • i = h • i

attribute [instance_reducible] Presentation.order Presentation.action
attribute [instance] Presentation.order Presentation.action Presentation.ordered

variable [Presentation S] {R : Frame S}

abbrev Pos (R : Frame S) := Presentation.space R
abbrev board (R : Frame S) := Presentation.board R
abbrev isFull (R : Frame S) := Presentation.full R
abbrev init (R : Frame S) := Presentation.inhabited R
abbrev posSize (R : Frame S) [SmallFrame R] := Presentation.bound R
abbrev coverBits (R : Frame S) {κ : Type 1} [FitsRows M κ] := Presentation.cover R (κ:=κ)

theorem marksSize {κ : Type 1} (R : Frame S) [SmallFrame R] (v : Size M κ) : Size M (Marked R.board κ) := by
  apply (R.posSize.prod (R.sizeI.bits v)).via (fun m => (m.dia,m.bits))
  intro m n e
  have t := Prod.mk.inj e
  exact Marked.ext t.1 (fun i k b =>
    iff_of_eq (congrArg (fun z : Bits R.I κ => z.bit i k b) t.2))

theorem sizeMark (R : Frame S) [SmallFrame R] : Size M (Marked R.board M) :=
  R.marksSize (Size.same M)

instance standardPresentation (U : Setup M N) : Presentation U where
  space R := R.D
  order _ := inferInstance
  action _ := inferInstance
  ordered _ := inferInstance
  full _ := Full
  board R := R.ground
  inhabited R := R.initial
  bound R _ := R.sizeD
  cover R _ _ := R.wide
  merge := joint
  repeatAt := by
    intro R p f
    obtain ⟨q,b,h⟩ := next f
    exact ⟨q,Tile.Along.below b,repeats f h b⟩
  centre := by
    intro R p f
    obtain ⟨j,h,b⟩ := DiagramForcing.Seed.marked (p:=p.val) f
    have k : p.val.contains j := let ⟨w,_,_,m⟩ := h; ⟨_,m⟩
    refine ⟨R.lift j (inside p k),b,?_⟩
    intro g l t a u e i w
    exact eqI (DiagramForcing.Seed.determine (g:=g.val) (h:=l.val) (r:=t.val)
      h a u (congrArg R.forget e) _ w)

end Frame
end Suborder
end Setup
end
end DiagramStage.Construction
