import FJ.SetTheory.PartitionPrinciple.Diagrams.Construction.Addresses

/-! A stage stores the inclusions from earlier stages. Keeping the
source of a link as an argument lets the result of the recursion have
one fixed type, even though its carriers need not be definitionally equal
at different times. -/
namespace DiagramStage
open LiftedProbe HorizontalProbe HorizontalWords
open Order (trans)
open DiagramStage.System (endpt root fits)
noncomputable section

namespace Construction
open HorizontalSuffix
variable {I : Type 1} [Index I] [Capacity I] {i j k : I}


structure Memo (I : Type 1) where
  obj : Stage I
  input : I → (B : Stage I) → Option (Link B obj)

namespace Memo
variable (X : I → Memo I) (Y : Memo I)

def put (X : I → Memo I) (j : I) (A : Stage I)
    (m : ∀ i, lt i j → Link (X i).obj A) : Memo I := by
  classical
  exact ⟨A,fun i B =>
    if i = j then if h : B = A then some (h.symm ▸ Link.same A) else none
    else if a : lt i j then if h : B = (X i).obj then some (h.symm ▸ m i a)
                            else none
         else none⟩

variable {X} {A : Stage I} {m : ∀ i, lt i j → Link (X i).obj A}

omit [Capacity I] in
theorem own (X : I → Memo I) (j : I) (A : Stage I) (m : ∀ i, lt i j → Link (X i).obj A) :
    (put X j A m).input j A = some (Link.same A) := by simp [put]

omit [Capacity I] in
theorem stored (a : lt i j) :
    (put X j A m).input i (X i).obj = some (m i a) := by
  simp [put,a.2,a]

end Memo

abbrev past (X : I → Memo I) (j : I) (_i : I) (_h : lt _i j) := X _i

def InitialSpan (A : Stage I) := Part.span (fun x => x = endpt A.E)

/-- No clause reads the run at a time later than j. The assertions
for the successor distinguish what is transported from the requested
stage i from what is inserted at the current time k. -/
structure Local (P : Policy I) (o : Calendar I) (j : I) (x : ∀ i, lt i j → Memo I) (v : Memo I) : Prop where
  valid : P.valid v.obj
  own : v.input j v.obj = some (Link.same v.obj)
  arrive : ∀ i (a : lt i j), ∃ u, v.input i (x i a).obj = some u
  commute : ∀ i k (a : lt i k) (b : lt k j),
    ∀ (u : Link (x i (ltDown a b.1)).obj (x k b).obj) (w : Link (x k b).obj v.obj),
      (x k b).input i (x i (ltDown a b.1)).obj = some u →
      v.input k (x k b).obj = some w →
      v.input i (x i (ltDown a b.1)).obj = some (u.next w)
  start : j = Index.first → ∀ z, (InitialSpan v.obj).mem z
  logged : ∀ k (a : lt k j), o.succ k = j →
    ∀ u, v.input k (x k a).obj = some u → u.Logged
  performed : ∀ k (a : lt k j), o.succ k = j →
    ∀ u, v.input k (x k a).obj = some u →
    ∀ i (h : i ≤ k), ∀ r, (x k a).input i (x i (ltSide h a)).obj = some r →
    ∀ t : Task (x i (ltSide h a)).obj, ∀ n, o.stamp i t n = k →
      P.accepts (Task.move r t) → Task.run u (Task.move r t)
  continuous : j ≠ Index.first → (∀ k, o.succ k ≠ j) →
    ∀ z : v.obj.T, ∃ i, ∃ a : lt i j, ∃ r, v.input i (x i a).obj = some r ∧
      ∃ y, z = r.use.low.run y

variable {P : Policy I} {o : Calendar I} {X : I → Memo I}

def Past (P : Policy I) (o : Calendar I) (X : I → Memo I) (j : I) :=
  ∀ i, lt i j → Local P o i (past X i) (X i)

def Successful (P : Policy I) (o : Calendar I) (X : I → Memo I) :=
  ∀ j, Local P o j (past X j) (X j)


namespace Local

variable (h : Local P o k (past X k) (X k))

include h in
theorem has (a : i ≤ k) : ∃ u, (X k).input i (X i).obj = some u := by
  by_cases l : i = k
  · subst i; exact ⟨_,h.own⟩
  exact h.arrive _ ⟨a,l⟩

def map (h : Local P o k (past X k) (X k)) (a : i ≤ k) : Link (X i).obj (X k).obj :=
  Classical.choose (h.has a)

theorem value (a : i ≤ k) : (X k).input i (X i).obj = some (h.map a) :=
  Classical.choose_spec (h.has a)

theorem atSelf : h.map Order.rfl = Link.same (X k).obj :=
  Option.some.inj ((h.value _).symm.trans h.own)

theorem through (g : Local P o j (past X j) (X j)) (a : i ≤ j) (b : j ≤ k) :
    (g.map a).next (h.map b) = h.map (trans a b) := by
  by_cases f : i = j
  · subst i; rw [g.atSelf,Link.sameNext]
  by_cases w : j = k
  · subst j; rw [h.atSelf,Link.nextSame]
  exact Option.some.inj
    ((h.commute i j ⟨a,f⟩ ⟨b,w⟩ _ _ (g.value a) (h.value b)).symm.trans (h.value _))

end Local

def choice (P : Policy I) (o : Calendar I) (j : I) (x : ∀ i, lt i j → Memo I) : Memo I := by
  classical
  exact if h : ∃ v, Local P o j x v then Classical.choose h
    else ⟨base I,fun _ _ => none⟩

def trajectory (P : Policy I) (o : Calendar I) : I → Memo I :=
  o.wf.fix (C:=fun _ => Memo I) (choice P o)

theorem extend (P : Policy I) (o : Calendar I)
    (step : ∀ (X : I → Memo I) j, Past P o X j → ∃ v, Local P o j (past X j) v) :
    Successful P o (trajectory P o) := by
  intro j
  induction j using o.wf.induction with
  | h j ih =>
    have e : trajectory P o j = choice P o j (past (trajectory P o) j) :=
      WellFounded.fix_eq o.wf (choice P o) j
    have k := step _ j ih
    rw [e]
    unfold choice
    rw [dif_pos k]
    exact Classical.choose_spec k

end Construction
end
end DiagramStage

#print axioms DiagramStage.Construction.extend
