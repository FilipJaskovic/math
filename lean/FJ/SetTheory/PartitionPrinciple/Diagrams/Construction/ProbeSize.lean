import FJ.SetTheory.PartitionPrinciple.Diagrams.Construction.WordSize
import FJ.SetTheory.PartitionPrinciple.Diagrams.Construction.Request

/-! Bounds for both horizontal and child positions of a probe.
Open symbols and old arrows are quotients of small sets of expressions. -/
namespace DiagramStage
open LiftedProbe HorizontalProbe HorizontalWords
open Order (trans)
open DiagramStage.System (endpt root fits)
noncomputable section

namespace Construction
variable {P T M L K I : Type 1} [Monoid T] [Order P] [Mul P] [System P T] [Capacity M]

open LiftedIntervals DiagramAlignments
open scoped LiftedLetters
attribute [local instance] mode Request.plan

omit [Order P] [Mul P] [System P T] in
theorem lowProbe (t : Size M T) (d : Path T) : Size M d.Carrier := by
  have s : Size M d.Letter := (Size.nat.prod t).quotient d.setoid
  have u : Size M (Point T d.Letter) :=
    Size.nat.via (fun _ => 0) (by rintro ⟨⟩ ⟨⟩ _; rfl)
  exact (allWords u (fun _ _ => t) (fun _ _ => s) _ _).via
    Element.word (fun _ _ h => Element.ext h)

section
variable {H : Type 1} [Monoid H] [Step H] [Bands H]
  {Q : Type 1} [Data Q H] [Original Q H] [Plan Q H] {d : H}

omit [Step H] [Bands H] [Data Q H] [Original Q H] [Plan Q H] [Capacity M] in
theorem cuts (h : Size M H) (d : H) : Size M (Cut Q d) :=
  h.via Cut.val (fun _ _ e => Cut.ext e)

omit [Bands H] [Plan Q H] [Capacity M] in
theorem old (h : Size M Q) (x y : Cut Q d) : Size M (Lift x y) :=
  (h.sub (Describes x y)).quotient _

omit [Bands H] in
theorem nodes (h : Size M H) (z : Cut Q d) : Size M (Node z) := by
  apply (Size.nat.prod (cuts (Q:=Q) h d)).via (fun x => (x.level,x.cut))
  intro x y e
  cases x; cases y; simp_all only [Prod.mk.injEq]

theorem symbols (h : Size M H) (k : Size M Q) (x z : Cut Q d) :
    Size M (LiftedLetters.Symbol x z) := by
  have l : Size M (LiftedLetters.Entry x z) := by
    apply ((nodes h z).pair (fun i => old k x i.cut)).image (fun e => ⟨e.1,e.2⟩)
    exact fun e => ⟨⟨e.node,e.word⟩,rfl⟩
  have u := l.quotient (LiftedLetters.Entry.setoid x z)
  let f : LiftedLetters.Symbol x z → Lift x (tip z) ⊕ LiftedLetters.OpenLetter x z
    | .closed _ _ c => .inl c
    | .fresh b => .inr b
  apply ((old k x (tip z)).sum u).via f
  rintro (_|_) (_|_) e <;> simp_all only [f,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq]

theorem lifted (h : Size M H) (k : Size M Q) : Size M (Position Q H) := by
  have s (d : H) : Size M (Span Q d) :=
    intervals (cuts (Q:=Q) h d) (old k) (symbols h k)
  apply (h.pair s).via (fun x => ⟨x.root,x.arc⟩)
  intro x y e
  cases x; cases y; simp_all only [Sigma.mk.injEq]
  cases e.1; cases e.2; rfl

end

variable [Joins T]
theorem probed (t : Size M T) (p : Size M P) (D : Request P T) :
    Size M D.path.Carrier ∧ Size M D.New :=
  ⟨lowProbe t _,lifted (lowProbe t _) (p.via Prev.val (fun _ _ e => Prev.ext e))⟩

end Construction
end
end DiagramStage

#print axioms DiagramStage.Construction.probed
