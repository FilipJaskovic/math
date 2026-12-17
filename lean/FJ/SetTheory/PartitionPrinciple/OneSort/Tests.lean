import FJ.SetTheory.PartitionPrinciple.OneSort.Decision

/-! Binary tests for the two comparison maps. -/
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

open CountableGround Event SymmetricTree Tree Name Event.Stage
open ProductName SymmetricTree.Stock
variable {e : State R.Pos R.I} {p q : R.Pos} {i j : R.I}

open Ground Ground.Arrays LocalClasses.Language
namespace Compare
variable {m : Tests R} (s : Compare m)

theorem le : s.a.dia ≤ s.q := s.along.below

def endMark : R.P :=
  ⟨s.q,s.a.bit,s.a.clear,fun w => R.board.mono s.le (s.a.covered w),s.a.thin⟩

theorem later : s.a ≤ s.endMark := ⟨s.le,id⟩

def sets := data s.along (Size.same ArraySize.K)
def list := rows m s.q (fun _ h => s.base _ (h.under s.le))

def rules : Rules s.sets where
  cut := Classical.choice (wellorderGround _)
  patterns := Classical.choice (wellorderGround _)
  stabilizers _ := Classical.choice (wellorderGround _)
  records := Classical.choice (wellorderGround _)
  codes := Classical.choice (wellorderGround _)
  lt := S.o.initialCodes.lt
  wf := S.o.initialCodes.wf
  line := S.o.initialCodes.line
  bound := S.o.initialCodes.bound
  twice := Setup.twice ArraySize.K

def binary := s.rules.flatTests s.list

theorem budget [SmallFrame R] : TestBudget s.sets s.list where
  cuts := binaryCuts
  diagrams := R.posSize.via Above.val (fun x y h => by cases x; cases y; cases h; rfl)
  points := R.sizeI
  group := R.sizeG.via PartGroup.Elem.val (fun _ _ h => PartGroup.Elem.ext h)
  vertices := countVertices s.q
  rows := S.rowSize (Size.same _)
  marks := R.sizeMark
  stock := sizeStock m (Size.same _)

theorem bound [SmallFrame R] : Small ArraySize.K s.binary :=
  s.budget.tests.either (s.budget.main s.rules)

def clauses := s.rules.mainClauses s.list (a:=s.a) rfl
def main := LocalClasses.shrink (s.sets.pos.fix.orbitLists s.list.stock s.clauses) (decode m)
def bits (c : (s.sets.basis (a:=s.a) rfl).Below) := c.val

theorem passed {F : Sheet R.I} (l : s.a.Live F)
    (gen : ∀ P, s.binary P → ∃ c, c.Read F ∧ P c) :
    ∃ (v : s.list.Resolves all F) (z : s.list.checks F),
      LowCases (s.list.language s.sets.wide v z) (R.board.has s.a.dia) (inParents s.sets)
        (atFirst (s.sets.pos.fix.orbitLists s.list.stock s.clauses) (fun b => b.val.Read F)) :=
  s.rules.lowResult (words m).stable rfl gen l ArraySize.large ArraySize.large
    (fun i t h j => Bool.noConfusion ((s.child i t h).symm.trans j))
    (rows m _ s.base).fixed s.split faithful (fun _ _ => id)

end Compare

end Construction.Plain
end
end DiagramStage
