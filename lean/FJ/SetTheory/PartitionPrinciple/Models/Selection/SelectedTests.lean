import FJ.SetTheory.PartitionPrinciple.Models.CountableGround.ArraySize
import FJ.SetTheory.PartitionPrinciple.Forcing.Queries.ShortTrials

/-! On the selected system, all tests for a pair of names or a
single parent fit in one run of the binary construction. -/

namespace DiagramStage.Construction
open LiftedProbe (Order)
open HorizontalProbe (Monoid)
open DiagramStage.System (source endpt root)
open DiagramForcing DiagramSelection LocalClasses
open Ground (Above)
noncomputable section

variable {M N κ : Type 1} [Index M]

open CountableGround.Closure
namespace Setup
variable {S : Setup M N}
namespace Suborder

namespace Frame
variable {R : Frame S}

variable {q : R.D} {r s : Above q} {v w : Vertex (Above q)}

open Ground
variable [Capacity M] {p : R.D}

open Ground.Arrays
variable {i j : R.I} {a : Marked R.ground κ}

variable {m : Membership R.ground κ} [Cuts κ] {c : Bits R.I κ}

theorem budget [SmallFrame R] (u : CutSize M κ) (z : payload p q κ)
    (e : ∀ g, R.ground.Fix q g → m.agrees g) :
    TestBudget z (rows (R:=R) m q e) where
  cuts := u
  diagrams := R.sizeD.via Above.val (fun x y h => by cases x; cases y; cases h; rfl)
  points := R.sizeI
  group := sizeH q
  vertices := countVertices q
  rows := S.rowSize u.length
  marks := R.sizeMarks u.length
  stock := sizeStock (R:=R) m u.length

theorem Parent.bound [SmallFrame R] (u : CutSize M κ) (b : Parent j p c) : Small M b.binary := by
  have t : TestBudget b.sets b.list := budget u b.sets (constantOK b.held (Tile.Along.below b.placed))
  exact t.array.either (t.forColumns _ _)

theorem Pair.bound [SmallFrame R] (u : CutSize M κ) (s : Pair m p c) : Small M s.binary := by
  have t : TestBudget s.outer s.left :=
    budget u s.outer (m:=m) (fun _ h => s.base _ (h.under s.le₁))
  have v : TestBudget s.inner s.right := budget u s.inner (constantOK s.held s.le₂)
  exact (t.tests.either v.tests).either
    ((t.main s.firstRules).either (v.forIn s.secondRules))

omit [Index M] [Capacity M] in
theorem binaryCuts [ArraySize] [ClosedRows ArraySize.K] {μ : Type 1} [Columns μ] : CutSize μ ArraySize.K :=
  ⟨Columns.length,fun i => Columns.length.under (ClosedRows.codes i)⟩
end Frame
end Suborder
end Setup
end
end DiagramStage.Construction
#print axioms DiagramStage.Construction.Setup.Suborder.Frame.Pair.bound
#print axioms DiagramStage.Construction.Setup.Suborder.Frame.Parent.bound
