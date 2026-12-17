import FJ.SetTheory.PartitionPrinciple.OneSort.Projection
import FJ.SetTheory.PartitionPrinciple.Diagrams.Construction.Archive

/-! An ordinary two-sort step supplies all the requested one-sort positions.
Replace its vertical category by intervals before starting the next step. -/
namespace DiagramStage
open LiftedProbe HorizontalProbe HorizontalWords
open Order (trans)
open DiagramStage.System (endpt root fits source)
noncomputable section
namespace Construction.Plain
variable {M L : Type 1} [Capacity M] {A B : Stage M}


abbrev flatten (B : Stage M) : Stage M where
  T := B.T
  P := Interval B.T
  lowBound := B.lowBound
  highBound := (B.lowBound.prod B.lowBound).via (fun x => (x.atX,x.atY))
    (fun _ _ e => Interval.ext (Prod.mk.inj e).1 (Prod.mk.inj e).2)
  weight := B.weight
  valid := B.valid
  E := collapse B.E
  full := B.full
  proper := B.proper

abbrev reduce (s : Simple A.P) (u : Link A B) : Link A (flatten B) where
  use := project s u.use
  lasts := u.lasts
  preserves := projectPreserves s u.preserves
  mark := congrArg collapse u.mark

def Clean {P T : Type 1} [Monoid T] [Order P] [Mul P] [System P T] (C : Pattern L P T) :=
  (∀ i, C.start i = 1) ∧ (∀ i j, C.joint i j → root (C.left i j) = endpt (C.left i j))

theorem cleanSend {P T U Q : Type 1} [Monoid T] [Order P] [Mul P] [System P T]
    [Monoid U] [Order Q] [Mul Q] [System Q U] (C : Pattern L P T) (u : Pass P Q) (a : Clean C) :
    Clean (C.send u) := by
  constructor
  · intro i
    exact (congrArg u.low.run (a.1 i)).trans u.unit
  intro i j k
  exact (u.active _).trans ((congrArg u.low.run (a.2 _ _ k)).trans (u.upper _).symm)

def accepts {A : Stage M} : Task A → Prop
  | .inl d => Saturated d
  | .inr (.inl c) => Clean c
  | .inr (.inr (.inl c)) => Clean c
  | .inr (.inr (.inr ⟨_,c⟩)) => Clean c

variable (s : Simple A.P) (u : Link A B)

theorem projectPattern {C : Pattern L A.P A.T} (a : Clean C)
    (h : Nonempty (C.send u.use).Solution) :
    Nonempty (C.send (reduce s u).use).Solution := by
  obtain ⟨w⟩ := h
  have b := cleanSend C u.use a
  have full (i : L) : root (w.embed i) = endpt (w.embed i) := by
    rw [←System.sourceEq,w.domain,b.1,Monoid.mulOne]
  refine ⟨⟨fun i => collapse (w.embed i),?_,w.comp,?_,?_,w.disjoint⟩⟩
  · intro i
    apply Monoid.cancel (x:=endpt (collapse (w.embed i)))
    rw [System.sourceEq]
    exact (System.sourceEq (w.embed i)).symm.trans (congrArg (endpt (w.embed i) * ·) (w.domain i))
  · intro i j k
    exact (collapse_mul (w.comp i j k).1).symm.trans
      ((congrArg collapse (w.joint i j k)).trans (collapse_mul (w.comp i j k).2))
  intro i j k
  have m := (w.meet i j k).2
  change Join (collapse (w.embed i)) (collapse (w.embed j))
      (collapse (w.embed i) * collapse ((C.send u.use).left i j)) ∧ _
  have r := collapse_mul (w.comp i j k).1
  rw [←r]
  refine ⟨Interval.together m ?_,?_⟩
  · change Join (root (w.embed i)) (root (w.embed j))
      (root (w.embed i * (C.send u.use).left i j))
    rw [full,full,System.mulRoot (w.comp i j k).1,b.2 i j k,←System.mulEnd (w.comp i j k).1]
    exact m
  rw [System.mulEnd (w.comp i j k).1] at m
  exact m

theorem projectProbe {D : Request A.P A.T} (z : Saturated D)
    (h : Task.run u (.inl D)) : Task.run (reduce s u) (.inl D) := by
  obtain ⟨m,b,t⟩ := h
  have r : ((project s u.use).send D).stop = collapse (u.use.send D).stop :=
    ((project s u.use).stop D).trans (congrArg collapse (u.use.stop D).symm)
  refine ⟨_,projectRecord s z b,?_⟩
  intro w f
  have j := t w f
  obtain ⟨p,a,l⟩ := System.joins ⟨_,j.left,j.right⟩
  rw [a.unique j] at l
  change Join (collapse m) (collapse (u.use.high.run w)) ((project s u.use).send D).stop
  rw [r]
  apply Interval.together l
  refine ⟨System.active j.left,System.active j.right,?_⟩
  intro y d e
  change root (u.use.send D).stop ≤ y
  rw [(u.use.send D).stopRoot]
  exact l.least (trans (System.bound _) d) (trans (System.bound _) e)

theorem act (t : Task A) (h : Task.run u t) (v : accepts t) : Task.run (reduce s u) t := by
  rcases t with d | d | d | ⟨n,d⟩
  · exact projectProbe s u v h
  · exact fun b => projectPattern s u (C:=d) v (h b)
  · exact fun b => projectPattern s u (C:=d) v (h b)
  exact fun b => projectPattern s u (C:=d) v (h b)

def policy (M : Type 1) [Capacity M] : Policy M where
  valid A := Simple A.P
  start := basic
  limit U _ h := atLimit U.tower h
  accepts := accepts
  act s t := by
    obtain ⟨B,u,l,h⟩ := Task.perform t
    exact ⟨_,reduce s u,simple,l,act s u t h⟩

end Construction.Plain
end
end DiagramStage

#print axioms DiagramStage.Construction.Plain.policy
