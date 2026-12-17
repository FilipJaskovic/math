import FJ.SetTheory.PartitionPrinciple.Diagrams.Construction.Conservative

/-!
For every overlap prescribed on the two sorts, the indicated product
of old embeddings is still the least common continuation after any
number of merger layers. A pair with no parent overlap stays disjoint.
-/
namespace DiagramStage
open LiftedProbe HorizontalProbe HorizontalWords DiagramMerger MergerWords
open DiagramStage.System (endpt root source fits)
open Monoid
open Order (trans)
noncomputable section

variable {P T I : Type 1} [Monoid T] [Joins T] [Order P] [Mul P] [System P T]
namespace Attachment
open Padded (prior piece)

variable (D : Attachment I P T) {i j : I} {p q : P}

abbrev New := Padded P D.Child
def keep (p : P) : D.New := prior p

def base (i : I) : P := (System.idAt (P := P) (D.start i)).choose

omit [Joins T] in
theorem baseOne (i : I) : endpt (D.base i) = 1 :=
  (System.idAt (P := P) (D.start i)).choose_spec.1

omit [Joins T] in
theorem baseRoot (i : I) : root (D.base i) = D.start i :=
  (System.idAt (P := P) (D.start i)).choose_spec.2

def least (i : I) : D.Child :=
  D.label i (D.base i) (leOfEq (D.baseRoot i).symm)

omit [Joins T] in
theorem minimal (i : I) : D.Is i (D.base i) (D.least i) := D.placed

omit [Joins T] in
theorem firstWithin {x : D.Child} (t : D.layer.inside i x) :
    D.layer.below (D.least i) x := by
  obtain ⟨p,h⟩ := t
  exact (D.layer.within (D.minimal i) h).mpr
    ((System.whole (D.baseOne i)).mpr (trans (leOfEq (D.baseRoot i)) (Exists.choose h)))

def center (i : I) : D.New := piece (D.least i)

theorem horizontal (i : I) : endpt (D.center i) = D.parent.first i := by
  change (piece (D.least i)).finish = _
  rw [Padded.pieceEnd]
  change Word.step 1 (D.front (D.least i)) = _
  rw [D.frontRep (D.minimal i),D.baseOne]
  rfl

theorem active (i : I) :
    root (D.center i) = D.parent.first i * Word.old (D.start i) := by
  change (piece (D.least i)).root = _
  rw [Padded.pieceRoot,D.parent.placed]
  change Word.step 1 (D.last (D.least i)) = _
  rw [D.lastRep (D.minimal i),D.baseRoot]
  rfl

theorem centerSource (i : I) : source (D.center i) = Word.old (D.start i) := by
  apply Monoid.cancel (x := endpt (D.center i))
  rw [System.sourceEq,D.horizontal,D.active]

theorem canAct (h : D.start i ≤ root p) : fits (D.center i) (D.keep p) := by
  rw [System.fitsIff,D.centerSource]
  exact Word.oldLE.mpr h

theorem position (h : D.start i ≤ root p) :
    D.center i * D.keep p = piece (D.label i p h) := by
  have k : fits (D.base i) p := by
    unfold fits Composable
    rw [D.baseRoot,D.baseOne,oneMul]
    exact h
  have u := D.thenRep (D.minimal i) k
  rw [System.leftUnit (D.baseOne i) k] at u
  exact (Padded.pieceMul ((D.whenFits (D.minimal i)).mpr k)).trans
    (congrArg piece (D.sameChild u D.placed))

theorem meetAt (w : Joint D.parent D.start D.rel i j) :
    D.center i * D.keep w.l = D.center j * D.keep w.r := by
  rw [D.position w.li,D.position w.rj]
  exact congrArg piece (Quotient.sound w.eqv)

theorem childStart (w : Joint D.parent D.start D.rel i j) :
    Join (D.least i) (D.least j) (D.label i w.l w.li) := by
  have a := D.placed (k := w.li)
  have b : D.Is j w.r (D.label i w.l w.li) := ⟨_,(Quotient.sound w.eqv).symm⟩
  refine ⟨D.firstWithin ⟨w.l,a⟩,D.firstWithin ⟨w.r,b⟩,?_⟩
  intro z h k
  obtain ⟨p,r,_⟩ := D.atMore (D.minimal i) h
  obtain ⟨q,s,_⟩ := D.atMore (D.minimal j) k
  obtain ⟨e,l⟩ := r
  obtain ⟨f,t⟩ := s
  obtain ⟨u,v,m,_⟩ := (w.leaves e f).mp (Quotient.exact (l.trans t.symm))
  exact (D.layer.within a ⟨e,l⟩).mpr (trans (System.extend v) (leOfEq m.symm))

theorem both (w : Joint D.parent D.start D.rel i j) :
    Join (D.center i) (D.center j) (D.center i * D.keep w.l) ∧
    Join (endpt (D.center i)) (endpt (D.center j)) (endpt (D.center i * D.keep w.l)) := by
  have k : Join (D.center i) (D.center j) (D.center i * D.keep w.l) := by
    rw [D.position w.li]
    exact Padded.pieceJoin (D.childStart w)
  obtain ⟨v,l,t⟩ := System.joins ⟨_,k.left,k.right⟩
  exact ⟨k,l.unique k ▸ t⟩

theorem disjoint (n : ∀ x y, D.parent.atPoint i x ≠ D.parent.atPoint j y) :
    ¬Compatible (endpt (D.center i)) (endpt (D.center j)) ∧
    ¬Compatible (D.center i) (D.center j) := by
  have z : ¬Compatible (endpt (D.center i)) (endpt (D.center j)) := by
    rw [D.horizontal,D.horizontal]
    rintro ⟨w,e,t⟩
    obtain ⟨u,rfl⟩ := leIff.mp e
    obtain ⟨v,l⟩ := leIff.mp t
    obtain ⟨x,y,r,_⟩ := (D.parent.overlap u v).mp l
    exact n x y (D.parent.equal.mpr r)
  exact ⟨z,fun ⟨_,l,k⟩ => z ⟨_,System.hor l,System.hor k⟩⟩

end Attachment
end
end DiagramStage
#print axioms DiagramStage.Attachment.both
#print axioms DiagramStage.Attachment.disjoint
