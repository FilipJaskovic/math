import FJ.SetTheory.PartitionPrinciple.Diagrams.Construction.StageUnion

/-! Instead of listing the operations in rounds one can assign each
request from stage i, with each repetition, its own time later than i.
Only the initial ordinal and its alphabet are needed to make the list. -/
namespace DiagramStage
open LiftedProbe HorizontalProbe HorizontalWords
open Order (trans)
open DiagramStage.System (endpt root fits)
noncomputable section

namespace Construction
open HorizontalSuffix
variable {I : Type 1} [Index I] [Capacity I] {i j k : I}


/-- Conditions on a stage and the tasks it must execute. The ordinary
two-sort run accepts every task. The one-sort run keeps only intervals. -/
structure Policy (M : Type 1) [Capacity M] where
  valid : Stage M → Prop
  start : valid (base M)
  limit : ∀ {J : Type 1} [Index J] {S : J → Stage M} (U : Layers S) (size : Size M J),
    (∀ j, valid (S j)) → valid (U.finish size)
  accepts : ∀ {A : Stage M}, Task A → Prop
  act : ∀ {A : Stage M}, valid A → ∀ t : Task A,
    ∃ (B : Stage M) (u : Link A B), valid B ∧ u.Logged ∧ (accepts t → Task.run u t)

def bothSorts (M : Type 1) [Capacity M] : Policy M where
  valid _ := True
  start := trivial
  limit _ _ _ := trivial
  accepts _ := True
  act _ t := by
    obtain ⟨B,u,v,w⟩ := Task.perform t
    exact ⟨B,u,trivial,v,fun _ => w⟩

structure Calendar (I : Type 1) [Index I] where
  first : ∀ i : I, Index.first ≤ i
  line : ∀ i j : I, i ≤ j ∨ j ≤ i
  wf : WellFounded (@lt I _)
  long : Tower.Long I
  initial : ∀ b : I, ¬Size {i // lt i b} I
  succ : I → I
  grows : ∀ i, lt i (succ i)
  next : ∀ i j, lt i j → succ i ≤ j

namespace Calendar
variable (o : Calendar I)

section
omit [Capacity I]
include o
theorem before (a : ¬i ≤ j) : lt j i :=
  ⟨(o.line i j).resolve_left a,fun e => a (leOfEq e.symm)⟩

theorem room (f : I → I) (h : Function.Injective f) (i : I) : ∃ j, i ≤ f j := by
  apply Classical.byContradiction
  intro p
  have e : ∀ j, lt (f j) i := fun j => o.before (fun k => p ⟨j,k⟩)
  exact o.initial i ⟨fun j => ⟨f j,e j⟩,fun _ _ u => h (congrArg Subtype.val u)⟩

theorem successor (a : lt i (o.succ j)) : i ≤ j := by
  apply Classical.byContradiction
  intro k
  exact a.2 (Order.antisymm a.1 (o.next _ _ (o.before k)))

theorem injective : Function.Injective o.succ := by
  intro x y h
  exact Order.antisymm (o.successor (h ▸ o.grows x)) (o.successor (h.symm ▸ o.grows y))

theorem separated (a : i ≠ j) : o.succ i ≤ j ∨ o.succ j ≤ i :=
  (o.line _ _).imp (fun b => o.next _ _ ⟨b,a⟩) (fun b => o.next _ _ ⟨b,Ne.symm a⟩)

end

include o in
theorem late : ∃ b : (I × I × I) → I, Function.Injective b ∧ ∀ x, x.1 ≤ b x := by
  have m := Size.same I
  obtain ⟨f,h⟩ := (m.prod (m.prod m)).prod m
  have a (x : I × I × I) := o.room (fun y => f (x,y))
    (fun _ _ t => (Prod.mk.inj (h t)).2) x.1
  exact ⟨fun x => f (x,Classical.choose (a x)),fun _ _ u => (Prod.mk.inj (h u)).1,
    fun x => Classical.choose_spec (a x)⟩

variable {A B : Stage I}

def stamp (i : I) (d : Task A) (n : I) : I :=
  Classical.choose o.late (i,Classical.choose (tasks A) d,n)

theorem ready (i : I) (d : Task A) (n : I) : i ≤ o.stamp i d n :=
  (Classical.choose_spec o.late).2 (i,Classical.choose (tasks A) d,n)

theorem earlier {d : Task A} {w : Task B} {l m : I}
    (h : o.stamp i d l = o.stamp j w m) : i = j :=
  (Prod.mk.inj ((Classical.choose_spec o.late).1 h)).1

theorem unique {d w : Task A} {l m : I} (h : o.stamp i d l = o.stamp i w m) :
    d = w ∧ l = m := by
  have e := (Prod.mk.inj (Prod.mk.inj ((Classical.choose_spec o.late).1 h)).2)
  exact ⟨Classical.choose_spec (tasks A) e.1,e.2⟩

def serves (P : Policy I) (k : I) (S : I → Stage I) (maps : ∀ i, i ≤ k → Link (S i) (S k))
    {B : Stage I} (u : Link (S k) B) : Prop :=
  ∀ i, ∀ a : i ≤ k, ∀ t : Task (S i), ∀ n, o.stamp i t n = k →
    P.accepts (Task.move (maps i a) t) → Task.run u (Task.move (maps i a) t)

theorem execute (P : Policy I) (k : I) (S : I → Stage I) (maps : ∀ i, i ≤ k → Link (S i) (S k))
    (v : P.valid (S k)) :
    ∃ (B : Stage I) (u : Link (S k) B), P.valid B ∧ u.Logged ∧ o.serves P k S maps u := by
  by_cases h : ∃ i, ∃ t : Task (S i), ∃ n, o.stamp i t n = k
  · obtain ⟨i,t,n,a⟩ := h
    have b : i ≤ k := a ▸ o.ready i t n
    obtain ⟨C,u,z,l,e⟩ := P.act v (Task.move (maps i b) t)
    refine ⟨C,u,z,l,?_⟩
    intro j d w m r
    have g := o.earlier (a.trans r.symm)
    subst j
    have f := (o.unique (a.trans r.symm)).1
    subst w
    exact e
  obtain ⟨B,u,z,c,_⟩ := P.act v (Task.extra (S k) |> Sum.inl)
  exact ⟨B,u,z,c,fun i _ t n r => False.elim (h ⟨i,t,n,r⟩)⟩

end Calendar

end Construction
end
end DiagramStage
#print axioms DiagramStage.Construction.Calendar.execute
