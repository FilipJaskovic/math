import FJ.SetTheory.PartitionPrinciple.Forcing.Ground.InputTables
import FJ.SetTheory.PartitionPrinciple.Forcing.SeedInterpretation

/-! Choose the assignment parameters in the choice ground. In the first
extension their order relations, as opposed to functions on sets of
subsets, are used to choose from the sets then present. -/

namespace DiagramStage.Construction
open LiftedProbe (Order)
open HorizontalProbe (Monoid)
open DiagramStage.System (source endpt root)
open DiagramForcing DiagramSelection LocalClasses
open Ground (Above)
noncomputable section

variable {M N κ : Type 1} [Index M] [Capacity M]


open Ground
namespace Setup
variable {S : Setup M N} {p q : S.conditions}

omit [Index M] in
def twice (M : Type 1) [Capacity M] : Arrays.Double M := by
  let w : Size M DiagramForcing.Two := Size.nat.under oneBit
  let size := w.prod (Size.same M)
  let f := Classical.choose size
  refine ⟨fun b x => f (b,x PUnit.unit),?_⟩
  intro u v x y k
  have h : (u,x PUnit.unit) = (v,y PUnit.unit) := Classical.choose_spec size k
  exact ⟨congrArg Prod.fst h,funext (fun _ => congrArg Prod.snd h)⟩

omit [Index M] in
def two (M : Type 1) [Capacity M] : PUnit.{2} → (DiagramForcing.Two → M) → M :=
  fun _ x => Classical.choose ((Size.same M).prod (Size.same M)) (x DiagramForcing.Two.lo,x DiagramForcing.Two.hi)

omit [Index M] in
theorem two_inj {a b : PUnit.{2}} {x y : DiagramForcing.Two → M} (h : two M a x = two M b y) :
    a = b ∧ x = y := by
  have e : (x DiagramForcing.Two.lo,x DiagramForcing.Two.hi) = (y DiagramForcing.Two.lo,y DiagramForcing.Two.hi) :=
    Classical.choose_spec ((Size.same M).prod (Size.same M)) h
  refine ⟨Subsingleton.elim _ _,funext ?_⟩
  intro l
  cases l
  · exact congrArg Prod.fst e
  exact congrArg Prod.snd e

def orders [Cuts κ] (Z : S.payload p q κ) : Rules Z where
  cut := Classical.choice (wellorderGround _)
  patterns := Classical.choice (wellorderGround _)
  stabilizers _ := Classical.choice (wellorderGround _)
  records := Classical.choice (wellorderGround _)
  codes := Classical.choice (wellorderGround _)
  lt := S.o.initialCodes.lt
  wf := S.o.initialCodes.wf
  line := S.o.initialCodes.line
  bound := S.o.initialCodes.bound
  twice := twice M

end Setup

namespace Ordinals

theorem many : DiagramForcing.Ample RowLength CodeSize := Capacity.large

variable {m : Membership S.ground RowLength}
def supplied (c : Bits (Setup.labels Labels) RowLength) (d : S.conditions)
    (h : Setup.hasSupport m) :=
  let plan := Classical.choice (onNames h c d)
  (Setup.orders plan.both.main,Setup.orders plan.both.next)

end Ordinals
end
end DiagramStage.Construction
open DiagramStage.Construction
#print axioms Setup.orders
#print axioms Setup.two_inj
#print axioms Ordinals.many
#print axioms Ordinals.supplied
