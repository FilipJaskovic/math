import FJ.SetTheory.PartitionPrinciple.OneSort.Presentation
import FJ.SetTheory.PartitionPrinciple.Models.Selection.SelectedSeed
import FJ.SetTheory.PartitionPrinciple.Cardinals.Ordered

/-! A support cannot supply the least label outside itself. -/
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

namespace Outside

def eligible (p : R.Pos) (i : R.I) := i.1 = false ∧ ¬R.board.has p i

theorem extraPoint (p : R.Pos) : ∃ i, eligible p i := by
  obtain ⟨q,a⟩ := extra p
  obtain ⟨i,j,e,l⟩ := Tile.freshEdge (p:=p.tile) (t:=q.tile) a q.full S.D.A.proper
  exact ⟨R.lift i (inside q.saved e.source),e.child,
    fun u => l (e.earlier a.below u).target⟩

theorem stable {g : R.G} (h : R.board.Fix p g) (u : eligible p i) :
    eligible p (g • i) := by
  refine ⟨(sortI g i).trans u.1,fun l => ?_⟩
  have a := h.inv _ l
  rw [cancelAct] at a
  exact u.2 (a.symm ▸ l)

def rest (p : R.Pos) : R.Point := portion (eligible p) (fun _ => none) point

theorem preserved (p : R.Pos) : fixes p (rest p) := by
  intro g k
  apply matching.mpr
  constructor
  · rintro ⟨i,u⟩
    exact ⟨⟨g • i,stable k u⟩,rfl,moveBadge g i⟩
  rintro ⟨i,u⟩
  have v := moveBadge (D:=R.Pos) g (Inv.inv g • i)
  rw [undoAct] at v
  exact ⟨⟨Inv.inv g • i,stable k.inv u⟩,rfl,v⟩

theorem old (p : R.Pos) : R.names.old (rest p) :=
  ⟨⟨[p],fun g k => preserved p g (k _ (List.mem_singleton.mpr rfl))⟩,fun _ => pointOld _⟩

variable {x : R.Point} {m n : R.P}

def ask (x : R.Point) (p : R.Pos) (i : R.I) :=
  R.run.basis.mem (Tree.pair none (rest p) (point i)) x

def clash (x : R.Point) (p : R.Pos) (m : R.P) :=
  ∃ i j, (ask x p i).holds m ∧ (ask x p j).holds m ∧ i ≠ j

def failure (x : R.Point) (p : R.Pos) (m : R.P) :=
  clash x p m ∨ ∀ n, m ≤ n → ∀ i, (ask x p i).holds n → R.board.has p i

def table (a : fixes m.dia x) (t : ∀ n, m ≤ n → ¬ clash x m.dia n) :
    MapTable m PUnit.{2} PEmpty.{2} where
  value n _ _ i := (ask x m.dia i).holds n
  up := fun k u => Value.stronger _ k u
  single := by
    intro n _ _ i j v b c
    exact Classical.byContradiction fun d => t _ v ⟨i,j,b,c,d⟩
  move := by
    intro g l n _ _ i b
    have s : move g (Tree.pair none (rest m.dia) (point i)) ≈ₜ
        Tree.pair none (rest m.dia) (point (g • i)) := by
      rw [move_pair]
      exact pair_match (preserved _ g l) (moveBadge _ _)
    exact ((atoms R.board ArraySize.K).mem_move atoms_move s (a g l)).mpr b

theorem dense (h : R.names.old x) : Event.dense (fun m => ∃ p, failure x p m) := by
  intro m
  obtain ⟨b,v,_,a⟩ := fullSupport h m
  by_cases k : ∃ n, b ≤ n ∧ clash x b.dia n
  · obtain ⟨n,u,l⟩ := k
    exact ⟨n,trans v u,_,.inl l⟩
  have t : ∀ n, b ≤ n → ¬clash x b.dia n := fun n y c => k ⟨n,y,c⟩
  refine ⟨b,v,b.dia,.inr ?_⟩
  intro n l i u
  obtain ⟨r,w,h⟩ := oneMore n i
  exact (table a t).noArgs (k:=PUnit.unit) (x:=fun j => j.elim) (trans l w) h
    (Value.stronger _ w u)

end Outside

end Construction.Plain
end
end DiagramStage
