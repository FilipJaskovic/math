import FJ.SetTheory.PartitionPrinciple.Diagrams.Construction.NextStage

/-! Form the union at each nonempty limit and close the recursion. -/
namespace DiagramStage
open LiftedProbe HorizontalProbe HorizontalWords
open Order (trans)
open DiagramStage.System (endpt root fits)
noncomputable section

namespace Construction
open HorizontalSuffix
variable {I : Type 1} [Index I] [Capacity I] {i j k : I}
variable {P : Policy I} {o : Calendar I} {X : I → Memo I}


structure Under {I : Type 1} [Index I] (j : I) where
  time : I
  prior : lt time j

@[instance_reducible] def below (o : Calendar I) (d : j ≠ Index.first) : Index (Under j) where
  le x y := x.time ≤ y.time
  rfl := Order.rfl
  trans := trans
  antisymm := by
    rintro ⟨i,a⟩ ⟨k,b⟩ h g
    have e : i = k := Order.antisymm h g
    subst k
    rfl
  first := ⟨Index.first,o.first _,Ne.symm d⟩
  later x y := by
    rcases o.line x.time y.time with a|a
    · exact ⟨y,a,Order.rfl⟩
    · exact ⟨x,Order.rfl,a⟩

theorem limitCase (h : Past P o X j) (d : j ≠ Index.first) (z : ∀ k, o.succ k ≠ j) :
    ∃ v, Local P o j (past X j) v := by
  letI := below o d
  let X' (a : Under j) := (X a.time).obj
  let U : Layers X' := {
    go := fun {i k} p => (h k.time k.prior).map (i:=i.time) p
    fixed i := (h _ i.prior).atSelf
    compose := fun {i l k} p q => (h _ k.prior).through (h _ l.prior) (i:=i.time) p q }
  have sm : Size I (Under j) :=
    (Size.same I).via Under.time (by rintro ⟨x,_⟩ ⟨y,_⟩ e; cases e; rfl)
  let B := U.finish sm
  let f (i : I) (a : lt i j) := U.incl sm ⟨i,a⟩
  let v := Memo.put X j B f
  refine ⟨v,P.limit U sm (fun i => (h _ i.prior).valid),Memo.own _ _ _ _,fun _ a => ⟨_,Memo.stored (m:=f) a⟩,?_,
    fun n => (d n).elim, fun k _ n => (z k n).elim,
    fun k _ n => (z k n).elim,?_⟩
  · intro i k a b w r cw cr
    have ew : w = (h k b).map a.1 := Option.some.inj (cw.symm.trans ((h k b).value a.1))
    have er : r = f k b := Option.some.inj (cr.symm.trans (Memo.stored b))
    subst w r
    have l : ((h k b).map a.1).next (f k b) = f i (ltDown a b.1) :=
      U.commutes sm (i:=⟨i,ltDown a b.1⟩) (j:=⟨k,b⟩) a.1
    exact (Memo.stored (m:=f) (ltDown a b.1)).trans (congrArg some l.symm)
  · intro _ _ x
    obtain ⟨⟨i,a⟩,y,k⟩ := U.covers sm x
    exact ⟨i,a,_,Memo.stored (m:=f) a,y,k⟩

theorem constructWith (P : Policy I) (o : Calendar I) : Successful P o (trajectory P o) := by
  apply extend
  intro X j v
  by_cases d : j = Index.first
  · subst j; exact firstCase _ _ _
  by_cases z : ∃ k, o.succ k = j
  · obtain ⟨k,rfl⟩ := z
    exact successorCase v
  exact limitCase v d (fun _ e => z ⟨_,e⟩)

theorem construct (o : Calendar I) :
    Successful (bothSorts I) o (trajectory (bothSorts I) o) :=
  constructWith _ _

end Construction
end
end DiagramStage

#print axioms DiagramStage.Construction.construct
