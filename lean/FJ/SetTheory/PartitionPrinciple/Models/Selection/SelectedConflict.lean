import FJ.SetTheory.PartitionPrinciple.Models.Selection.SelectedSupports

/-! A proposed graph can either be forced to collide, or forced
to miss every possible pair of parents for a specified child.
The test allows the input parent to vary as well. -/

namespace DiagramStage.Construction
open LiftedProbe (Order)
open HorizontalProbe (Monoid)
open DiagramStage.System (source endpt root)
open DiagramForcing DiagramSelection LocalClasses
open Ground (Above)
noncomputable section

variable [ArraySize] {μ N : Type 1} [Index μ] [Columns μ]

open CountableGround.Closure
namespace Setup
variable {S : Setup μ N}
namespace Suborder

namespace Frame
variable {R : Frame S}


open CountableGround Event SymmetricTree Tree Name Event.Stage
open ProductName SymmetricTree.Stock
variable {e : State R.D R.I} {p q : R.D} {i j : R.I}

namespace Conflict
variable {x : R.Point} {m n : R.P} {t : Option DiagramForcing.Two → R.I}


def test (t : Option DiagramForcing.Two → R.I) (i : R.I) : R.Point :=
  Tree.pair none (Tree.pair none (point (t none)) (point i))
    (Tree.pair none (point (t (some .lo))) (point (t (some .hi))))

def query (x : R.Point) (t : Option DiagramForcing.Two → R.I) (i : R.I) :=
  R.run.basis.mem (test t i) x

theorem shift (g : R.G) (t : Option DiagramForcing.Two → R.I) (i : R.I) :
    move g (test t i) ≈ₜ test (fun l => g • t l) (g • i) := by
  unfold test
  rw [move_pair,move_pair,move_pair]
  exact pair_match (pair_match (moveBadge _ _) (moveBadge _ _))
    (pair_match (moveBadge _ _) (moveBadge _ _))

def clash (x : R.Point) (m : R.P) :=
  ∃ t i j, (query x t i).holds m ∧ (query x t j).holds m ∧ i ≠ j
def misses (x : R.Point) (m : R.P) (i : R.I) :=
  i.1 = false ∧ ∀ n, m ≤ n → ∀ t : Option DiagramForcing.Two → R.I, (∀ k, (t k).1 = true) →
    ¬(query x t i).holds n

def stop (x : R.Point) (m : R.P) := clash x m ∨ ∃ i, misses x m i

def table (h : fixes m.dia x) (u : ∀ n, m ≤ n → ¬clash x n) :
    MapTable m PUnit.{2} (Option DiagramForcing.Two) where
  value p _ t i := (query x t i).holds p
  up := fun a b => Value.stronger _ a b
  single := by
    intro n _ t i j a b c
    exact Classical.byContradiction fun d => u _ a ⟨t,i,j,b,c,d⟩
  move := by
    intro g v n _ t i a
    exact ((atoms R.ground ArraySize.K).mem_move atoms_move (shift g t i) (h g v)).mpr a

theorem bound (u : MapTable m PUnit.{2} (Option DiagramForcing.Two)) (b : Full m.dia)
    (v : m ≤ n) (d : Edge n.dia i j)
    (a : ∀ k, (t k).1 = true) (h : u.value n PUnit.unit t i) : R.ground.has m.dia j := by
  obtain ⟨r,l,c⟩ := allThreeLabels n t
  have z : Edge r.dia i j := R.roster.later l.dia d
  obtain ⟨s,w⟩ := Tile.existsWindow (q:=m.dia.val) (r:=r.dia.val)
    b (Order.trans v l).dia
  let y : R.D := ⟨s,Frame.down r.dia w.under⟩
  have p : R.ground.has y i := u.fixes (Order.trans v l)
    (s:=y) w.over w.under (fun k => w.parents (a k) (c k)) (Tile.Edge.source z) (u.up l h)
  exact (w.children z).mp p

theorem denseTest (h : R.names.old x) : Event.dense (stop x) := by
  intro m
  obtain ⟨b,v,f,d⟩ := fullSupport h m
  by_cases k : ∃ n, b ≤ n ∧ clash x n
  · obtain ⟨n,u,l⟩ := k
    exact ⟨n,Order.trans v u,.inl l⟩
  have z : ∀ n, b ≤ n → ¬clash x n := fun n y c => k ⟨n,y,c⟩
  obtain ⟨q,a,l⟩ := next f
  obtain ⟨i,j,y,o⟩ := Tile.freshEdge a l S.D.A.proper
  let i' := R.lift i (inside q y.source)
  let j' := R.lift j (inside q y.target)
  have r : b.dia ≤ q := Tile.Along.below a
  let n := enlarge b q r
  have t : b ≤ n := enlargeLe r
  refine ⟨n,Order.trans v t,.inr ⟨i',y.child,?_⟩⟩
  intro w s g u k
  exact o (bound (table d z) f (Order.trans t s)
    (R.roster.later s.dia (show Edge n.dia i' j' from y)) u k)

end Conflict
end Frame
end Suborder
end Setup
end
end DiagramStage.Construction
open DiagramStage.Construction.Setup.Suborder.Frame
#print axioms Conflict.denseTest
