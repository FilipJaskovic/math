import FJ.SetTheory.PartitionPrinciple.Diagrams.Construction.Capacity
import FJ.SetTheory.PartitionPrinciple.Diagrams.Construction.Patterns
import FJ.SetTheory.PartitionPrinciple.Diagrams.Construction.Initial
import FJ.SetTheory.PartitionPrinciple.Diagrams.Construction.Tower

/-! Bounds on finite tables, probe requests, a merger and a directed union. -/
namespace DiagramStage
open LiftedProbe HorizontalProbe HorizontalWords
open Order (trans)
open DiagramStage.System (endpt root fits)
noncomputable section

namespace Construction
variable {P T M L K I : Type 1} [Monoid T] [Order P] [Mul P] [System P T] [Capacity M]


theorem generators : Size M Initial.Power :=
  Size.nat.via Initial.Power.n (fun _ _ e => Initial.Power.ext e)

theorem initialCuts : Size M Initial.Cut :=
  (generators.prod generators).via (fun x => (x.atX,x.atY))
    (fun _ _ e => Initial.Cut.ext (Prod.mk.inj e).1 (Prod.mk.inj e).2)

theorem probeRequests (p : Size M P) : Size M (Request P T) := by
  apply (p.prod (p.prod (p.prod (p.seq.prod Size.bool)))).via
    (fun d => (d.alpha,d.beta,d.ret,d.row,d.horizontal))
  intro a b h
  cases a; cases b; simp_all only [Prod.mk.injEq]

omit [Monoid T] [Order P] [Mul P] [System P T] in
theorem tables (h : Size Nat L) (t : Size M T) (p : Size M P) :
    Size M (Pattern L P T) := by
  have a := t.family h
  have b := a.family h
  have c := (p.family h).family h
  have d := (Size.prop (M:=M) |>.family h).family h
  apply (a.prod (d.prod (b.prod (b.prod (d.prod (c.prod c)))))).via
    (fun x => (x.start,x.meet,x.first,x.second,x.joint,x.left,x.right))
  intro u v e
  cases u; cases v; simp_all only [Prod.mk.injEq]

open MergerWords

omit [Monoid T] in
theorem mergerWords (t : Size M T) (k : Size M K) : Size M (Word T K) := by
  apply Size.words t k Word.old Word.step
  intro w
  induction w with
  | old x => exact ⟨x,[],rfl⟩
  | step _ y ih =>
    obtain ⟨x,l,rfl⟩ := ih
    exact ⟨x,l ++ [y],by rw [List.foldl_append]; rfl⟩

omit [Order P] [Mul P] in
theorem mergerChains (p : Size M P) (l : Size M L) : Size M (Chain P L) := by
  apply Size.words p l Chain.one Chain.step
  intro w
  induction w with
  | one x => exact ⟨x,[],rfl⟩
  | step _ y ih =>
    obtain ⟨x,u,rfl⟩ := ih
    exact ⟨x,u ++ [y],by rw [List.foldl_append]; rfl⟩

variable [Joins T]

theorem merged (t : Size M T) (p : Size M P) (l : Size M L) (A : Attachment L P T) :
    Size M (Word T A.parent.Space) ∧ Size M (Padded P A.Child) := by
  have low := mergerWords t ((l.prod t).quotient A.parent.eqv)
  have high : Size M (Place P A.start) := by
    apply (l.prod p).via (fun x => (x.index,x.val))
    intro x y e
    cases x; cases y; simp_all only [Prod.mk.injEq]
  refine ⟨low,?_⟩
  apply ((mergerChains p (high.quotient A.rel)).prod low).via (fun x => (x.main,x.root))
  intro x y e
  cases x; cases y; simp_all only [Prod.mk.injEq]

theorem union [Index I] (D : Series I) (h : Size M I) (c : ∀ i, Size M (D.X i)) :
    Size M D.Limit := (h.pair c).quotient D.relation

end Construction
end
end DiagramStage
