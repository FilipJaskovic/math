import FJ.SetTheory.PartitionPrinciple.Diagrams.Construction.RecordsAt

/-! Verification of the initial and successor clauses of the recursion. -/
namespace DiagramStage
open LiftedProbe HorizontalProbe HorizontalWords
open Order (trans)
open DiagramStage.System (endpt root fits)
noncomputable section

namespace Construction
open HorizontalSuffix
variable {I : Type 1} [Index I] [Capacity I] {i j k : I}
variable {P : Policy I} {o : Calendar I} {X : I → Memo I}


theorem firstCase (P : Policy I) (o : Calendar I) (X : I → Memo I) :
    ∃ v, Local P o Index.first (past X Index.first) v := by
  have no (i : I) (h : lt i Index.first) : False := h.2 (Order.antisymm h.1 (o.first _))
  let u : ∀ i, lt i Index.first → Link (X i).obj (base I) := fun i h => False.elim (no _ h)
  refine ⟨Memo.put X Index.first (base I) u,P.start,Memo.own _ _ _ _,?_,?_,?_,?_,?_,?_⟩
  · exact fun i h => (no i h).elim
  · exact fun _ i _ h => (no i h).elim
  · intro _
    change ∀ z : Initial.Power, (InitialSpan (base I)).mem z
    rintro ⟨n⟩
    induction n with
    | zero => exact Part.unit _
    | succ n ih =>
      exact (InitialSpan (base I)).mul ih
        (Part.Words.letter (x:=endpt Initial.E) rfl)
  · exact fun i h => (no i h).elim
  · exact fun i h => (no i h).elim
  · exact fun h => (h rfl).elim

theorem successorCase (h : Past P o X (o.succ k)) :
    ∃ v, Local P o (o.succ k) (past X (o.succ k)) v := by
  let z := h k (o.grows k)
  let m := fun i (b : i ≤ k) => z.map b
  obtain ⟨B,u,w,l,s⟩ := o.execute P k (fun i => (X i).obj) m z.valid
  let f (i : I) (a : lt i (o.succ k)) := (m i (o.successor a)).next u
  let v := Memo.put X (o.succ k) B f
  have last : v.input k (X k).obj = some u := by
    have t := Memo.stored (m:=f) (o.grows k)
    dsimp only [f,m] at t
    rw [z.atSelf,Link.sameNext] at t
    exact t
  refine ⟨v,w,Memo.own _ _ _ _,fun _ a => ⟨_,Memo.stored (m:=f) a⟩,?_,?_,?_,?_,?_⟩
  · intro i j a b w r cw cr
    have ew : w = (h j b).map a.1 := Option.some.inj (cw.symm.trans ((h j b).value a.1))
    have er : r = f j b := Option.some.inj (cr.symm.trans (Memo.stored b))
    subst w r
    have l : ((h j b).map a.1).next (f j b) = f i (ltDown a b.1) :=
      (Link.assoc _ _ _).symm.trans (congrArg (fun r => Link.next r u)
        (z.through (h j b) a.1 (o.successor b)))
    exact (Memo.stored (m:=f) (ltDown a b.1)).trans (congrArg some l.symm)
  · intro e
    have a : o.succ k ≤ k := trans (leOfEq e) (o.first _)
    exact False.elim ((o.grows k).2 (Order.antisymm (o.grows k).1 a))
  · intro i _ e r a
    have f := o.injective e
    subst i
    have b : r = u := Option.some.inj (a.symm.trans last)
    subst r
    exact l
  · intro i _ e r a
    have f := o.injective e
    subst i
    have b : r = u := Option.some.inj (a.symm.trans last)
    subst r
    intro j p g d t n y
    have eg : g = z.map p := Option.some.inj (d.symm.trans (z.value p))
    subst g
    exact s j p t n y
  · exact fun _ a => (a _ rfl).elim

end Construction
end
end DiagramStage
