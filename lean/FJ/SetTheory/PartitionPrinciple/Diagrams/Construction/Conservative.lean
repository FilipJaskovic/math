import FJ.SetTheory.PartitionPrinciple.Diagrams.Construction.MergeStage

/-!
The merged system has the old positions below each old position
and realizes the joins in a single new layer without changing them.
-/
namespace DiagramStage
open LiftedProbe HorizontalProbe HorizontalWords MergerWords
open DiagramStage.System (endpt root fits)
open ChildLayer (tip last)
open Action (push)
open Monoid
open Order (trans)
noncomputable section

variable {P T L K : Type 1} [Monoid T] [Action T K] [Order P] [Mul P] [System P T] [ChildLayer L P T K]

namespace Padded
variable {a b c w : Padded P L} {p q : P} {x y : L} {d e : Word T K}


theorem orderPrior : (prior p : Padded P L) ≤ prior q ↔ p ≤ q := by
  constructor
  · exact fun h => Chain.firstLe.mp h.1
  intro h
  exact lower (u := .one p) trivial (Chain.firstLe.mpr h)

theorem fitsPrior : Matches (prior p : Padded P L) (prior q) ↔ fits p q := Word.oldLE

theorem priorMul (k : fits p q) :
    (prior p : Padded P L) * prior q = prior (p*q) := by
  have h := fitsPrior (L := L) |>.mpr k
  exact ext (core h) ((mulRoot h).trans (congrArg Word.old (System.mulRoot k).symm))

theorem previous (k : a ≤ prior p) : ∃ q, a = prior q := by
  have low : a.main ≤ Chain.one p := k.1
  obtain ⟨q,e⟩ : ∃ q, a.main = Chain.one q := by
    generalize a.main = x at low ⊢
    cases low with
    | first => exact ⟨_,rfl⟩
  obtain ⟨u,v⟩ := Word.noDivisors (x := System.root p) k.2
  have r : a.main.level.rank = a.root.rank := by rw [e,v]; rfl
  exact ⟨q,ext e ((a.pad.exact r).symm.trans (congrArg Chain.level e))⟩

theorem priorJoin {r : P} (j : Join p q r) :
    Join (prior p : Padded P L) (prior q) (prior r) := by
  refine ⟨orderPrior.mpr j.left,orderPrior.mpr j.right,?_⟩
  intro w l k
  exact lower (u := .one r) trivial ((Chain.oneJoin j).least l.1 k.1)

def piece (x : L) : Padded P L := bare (u := .step (.one System.identity) x)
  ⟨trivial,congrArg Word.old (System.base.trans System.top.symm)⟩

theorem pieceEnd (x : L) : (piece x).finish = Word.step 1 (tip x) := by
  change Word.step (Word.old (endpt System.identity)) _ = _
  rw [System.top]
  rfl

theorem pieceRoot (x : L) : (piece x).root = Word.step 1 (last x) := by
  change Word.step (Word.old (endpt System.identity)) _ = _
  rw [System.top]
  rfl

theorem pieceFits : Matches (piece x) (prior p) ↔ last x ≤ push (tip x) (System.root p) :=
  Word.stepLE

theorem pieceMul (k : last x ≤ push (tip x) (System.root p)) :
    piece x * prior p = piece (ChildLayer.act x p) := by
  have h := pieceFits.mpr k
  refine ext (core h) ?_
  rw [mulRoot h,pieceRoot,pieceEnd,ChildLayer.actRoot k]
  rfl

theorem pieceOrder : piece x ≤ piece y ↔ x ≤ y := by
  constructor
  · exact fun h => Chain.layerLe.mp h.1
  exact fun h => lower (piece x).valid (Chain.layerLe.mpr h)

theorem pieceJoin {z : L} (j : Join x y z) : Join (piece x) (piece y) (piece z) := by
  refine ⟨pieceOrder.mpr j.left,pieceOrder.mpr j.right,?_⟩
  intro w l k
  exact lower (piece z).valid ((Chain.stepJoin j).least l.1 k.1)

end Padded
end
end DiagramStage
#print axioms DiagramStage.Padded.previous
#print axioms DiagramStage.Padded.pieceJoin
