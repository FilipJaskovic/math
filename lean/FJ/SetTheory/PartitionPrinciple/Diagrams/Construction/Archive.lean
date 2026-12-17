import FJ.SetTheory.PartitionPrinciple.Diagrams.Construction.Served

/-! Interpret the horizontal changes in the final monoid, in the
actual order of execution. At a limit, use the fact that every element
appeared earlier, without changing the order of operations. -/
namespace DiagramStage
open LiftedProbe HorizontalProbe HorizontalWords
open Order (trans)
open DiagramStage.System (endpt root fits)
noncomputable section

namespace Construction
open HorizontalSuffix
variable {I : Type 1} [Index I] [Capacity I] {i j k : I}
variable {o : Calendar I} {X : I → Memo I}

namespace Successful
variable {P : Policy I} (r : Successful P o X)


def view (i : I) : Inclusion (X i).obj.T r.result.T :=
  Inclusion.fromPass (r.D.inclusion i)

def part (i : I) : Part r.result.T :=
  (r.view i).send (Part.total _)

theorem expands (a : i ≤ j) : (r.part i).sub (r.part j) := by
  rintro _ ⟨y,_,rfl⟩
  exact ⟨(r.D.next a).low.run y,trivial,(r.D.lowMap a y).symm⟩

def act (i : I) := Classical.choose (r.logged i)

theorem active (i : I) :
    (r.act i).inc = Inclusion.fromPass (r.D.next (o.grows i).1) :=
  Classical.choose_spec (r.logged i)

def event (i : I) : Record r.result.T :=
  (r.act i).record (r.view (o.succ i))

theorem old (i : I) : (r.event i).old = r.part i := by
  change (((r.act i).inc.comp (r.view _)).send _) = _
  rw [r.active]
  have e := r.D.lowMap (o.grows i).1
  apply Part.eq
  · rintro _ ⟨x,_,rfl⟩
    exact ⟨x,trivial,e x⟩
  rintro _ ⟨x,_,rfl⟩
  exact ⟨x,trivial,(e x).symm⟩

theorem full (i : I) : (r.event i).full = r.part (o.succ i) :=
  (r.act i).step (r.view _)

theorem entry (i : I) :
    (r.view i).run (endpt (X i).obj.E) = endpt r.result.E :=
  ((r.D.inclusion i).upper _).symm.trans (congrArg endpt (r.layers.markAt i))

theorem beginning : (r.part Index.first).sub (InitialSpan r.result) := by
  let v := r.view Index.first
  have k : (InitialSpan (X Index.first).obj).sub (v.pull (InitialSpan r.result)) := by
    apply Part.included
    rintro y rfl
    exact Part.Words.letter (r.entry _)
  rintro _ ⟨x,_,rfl⟩
  exact k ((r _).start rfl x)

theorem exhaust (i : I) (x : r.result.T) (l : (r.event i).old.mem x) :
    (InitialSpan r.result).mem x ∨ ∃ j, lt j i ∧ (r.event j).full.mem x := by
  rw [r.old] at l
  by_cases h : i = Index.first
  · subst i; exact Or.inl (r.beginning l)
  by_cases g : ∃ j, o.succ j = i
  · obtain ⟨j,rfl⟩ := g
    exact .inr ⟨j,o.grows j,by rw [r.full]; exact l⟩
  obtain ⟨y,_,rfl⟩ := l
  obtain ⟨j,b,u,e,z,p⟩ := (r i).continuous h (fun _ k => g ⟨_,k⟩) y
  have f : u = (r i).map b.1 := Option.some.inj (e.symm.trans ((r i).value b.1))
  subst u
  refine .inr ⟨j,b,?_⟩
  rw [r.full]
  exact r.expands (o.grows j).1 ⟨z,trivial,(congrArg (r.view i).run p).trans
    (r.D.lowMap b.1 z)⟩

def history : History I r.result.T where
  founded := o.wf
  line := o.line
  initial := endpt r.result.E
  event := r.event
  first i := by
    rw [r.old]
    exact ⟨_,trivial,(r.entry i).symm⟩
  chain := by
    intro j i h
    rw [r.full,r.old]
    exact r.expands (o.next _ _ h)
  prior := r.exhaust
  covers := by
    intro x
    obtain ⟨i,y,e⟩ := r.D.enter x
    refine .inr ⟨i,?_⟩
    rw [r.full]
    exact r.expands (o.grows i).1 ⟨y,trivial,e⟩

end Successful
end Construction
end
end DiagramStage

#print axioms DiagramStage.Construction.Successful.history
