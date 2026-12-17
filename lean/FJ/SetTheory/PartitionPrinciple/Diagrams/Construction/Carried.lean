import FJ.SetTheory.PartitionPrinciple.Diagrams.Construction.Inclusions

/-! A record attached at its birth and carried through all subsequent
steps. In particular two different insertions of the same request have
only the prescribed overlap. -/
namespace DiagramStage
open LiftedProbe HorizontalProbe HorizontalWords
open Order (trans)
open DiagramStage.System (endpt root fits)
noncomputable section

variable {P Q R T U V : Type 1} [Monoid T] [Order P] [Mul P] [System P T]
  [Monoid U] [Order Q] [Mul Q] [System Q U]
  [Monoid V] [Order R] [Mul R] [System R V]

namespace Request

structure Carried (D : Request P T) (m : P) : Prop where
  active : D.horizontal = false → root m = endpt m
  horizontal : D.horizontal = true → root m = endpt D.stop
  accepts : fits m D.beta
  aligns : m * D.beta = D.stop
  includes : ∀ i, D.row i ≤ m
  profile : ∀ f, f ≤ D.alpha → (∀ i, ¬ f ≤ D.row i) →
    ∃ j, Join f m j ∧ root j = root D.stop
  strong : D.horizontal = true → ∀ f, f ≤ D.alpha → (∀ i, ¬ f ≤ D.row i) →
    ∃ j, Join f m j ∧ endpt j = endpt D.stop
  test : Trace (endpt D.alpha) (endpt m) (endpt D.stop) D.pathVal

variable {m : P} {D : Request P T}
theorem Carried.le (h : D.Carried m) : m ≤ D.stop :=
  h.aligns ▸ System.extend h.accepts

/-- A single horizontal exit forces the whole join. -/
theorem Carried.separate {w : P} (h : D.Carried m) (k : D.Carried w)
    (out : ∀ {r}, endpt m ≤ r → endpt w ≤ r → endpt D.stop ≤ r) :
    Join m w D.stop := by
  refine ⟨h.le,k.le,?_⟩
  intro r a b
  obtain ⟨j,l,d⟩ := System.joins ⟨D.stop,h.le,k.le⟩
  have t : endpt D.stop ≤ endpt j := out d.left d.right
  have c := l.least h.le k.le
  exact trans (System.vertical c Order.rfl
    (Order.antisymm t (System.hor c))
    (trans (leOfEq D.stopRoot) (trans t (System.bound j)))) (l.least a b)

open LiftedIntervals DiagramAlignments
attribute [local instance] mode plan stage
variable [Joins T] (D : Request P T)

theorem track :
    Trace (endpt (D.out.send D).alpha) D.path.m (endpt (D.out.send D).stop)
      (D.out.send D).pathVal := by
  rw [D.out.stop]
  have h := D.path.profile
  refine ⟨h.apart,?_⟩
  intro x r l k z n
  have f : ¬ D.path.ofOld (endpt D.alpha * endpt D.ret) ≤ r := by
    rw [← D.stopEnd]
    exact n
  obtain ⟨i,g⟩ := h.early l k z f
  cases i with
  | zero => exact ⟨0,trans g (initial _)⟩
  | succ i =>
    refine ⟨i,?_⟩
    rw [D.out.atPath]
    exact g

theorem insert : ∃ m : D.New, (D.out.send D).Carried m ∧ endpt m = D.path.m := by
  obtain ⟨m,t,a,b,c,f,r,q⟩ := D.realize
  refine ⟨m,⟨fun s => (a s).trans t.symm,?_,c,?_,r.inside,?_,?_,?_⟩,t⟩
  · intro s
    rw [D.out.stop]
    exact b s
  · rw [D.out.stop]; exact f
  · rw [D.out.stop]; exact r.exactAt
  · rw [D.out.stop]; exact fun k => (q k).parents
  change endpt m = D.path.m at t
  rw [t]
  exact D.track


theorem cross {m : D.New} (t : endpt m = D.path.m) {w : P} (h : D.Carried w)
    {r : D.path.Carrier} (a : endpt m ≤ r) (b : endpt (D.out.high.run w) ≤ r) :
    endpt (D.out.send D).stop ≤ r := by
  rw [t] at a
  rw [D.out.stop,D.out.upper,D.stopEnd]
  have n : ¬D.path.ofOld (endpt w) ≤ D.path.m := by
    intro k
    obtain ⟨i,l⟩ := D.profile (inBase _ _) k
    exact h.test.apart (trans ((compare _).mp l) (D.underTop _))
  have u := boundaryOld (s := D.path.m) ⟨_,rfl⟩ (inBase _ _) n a b
  exact trans (leOfEq D.path.stop.symm) u

theorem traces {h s z : T} {p : Nat → T} (a : Trace h s z p) :
    Position.PriorTrace (D.path.ofOld h) (D.path.ofOld s) (D.path.ofOld z)
      (fun i => D.path.ofOld (p i)) := by
  refine ⟨fun k => a.apart ((compare _).mp k),?_⟩
  rintro _ _ ⟨x,rfl⟩ ⟨r,rfl⟩ u v w l
  obtain ⟨i,k⟩ := a.early ((compare _).mp u) ((compare _).mp v)
    ((compare _).mp w) (fun e => l ((compare _).mpr e))
  exact ⟨i,(compare _).mpr k⟩

theorem trackNext {A : Request P T} (h : A.Carried m) :
    Trace (endpt (D.out.send A).alpha) (endpt (D.out.high.run m)) (endpt (D.out.send A).stop)
      (D.out.send A).pathVal := by
  rw [D.out.stop,D.out.upper,D.out.upper]
  have e : endpt (D.out.send A).alpha = D.path.ofOld (endpt A.alpha) := rfl
  rw [e,show (D.out.send A).pathVal = fun i => D.path.ofOld (A.pathVal i)
    from funext (D.out.atPath A)]
  exact (D.traces h.test).next (inBase _ _) (inBase _ _)

theorem record {A : Request P T} (h : A.Carried m) :
    Recorded (D.base A.alpha) (D.base m) (D.base A.stop) (fun i => D.base (A.row i)) := by
  refine ⟨System.extend A.fit,h.le,h.includes,?_⟩
  intro f l n
  obtain ⟨j,k,z⟩ := h.profile f.val l n
  exact ⟨D.base j,⟨k.left,k.right,fun {s} u w => k.least (w := s.val) u w⟩,
    congrArg D.path.ofOld z⟩


theorem horizontalNext {A : Request P T} (h : A.Carried m) (k : A.horizontal = true) :
    HorizontalRecord (D.includeOld A.alpha) (D.includeOld m) (D.includeOld A.stop)
      (fun i => D.includeOld (A.row i)) := by
  have c : HorizontalRecord (D.base A.alpha) (D.base m) (D.base A.stop)
      (fun i => D.base (A.row i)) := by
    refine ⟨D.record h,?_⟩
    intro f l n
    obtain ⟨j,t,z⟩ := h.strong k f.val l n
    exact ⟨D.base j,⟨t.left,t.right,fun {s} u w => t.least (w := s.val) u w⟩,
      congrArg D.path.ofOld z⟩
  have b := D.traces h.test
  have e : A.pathVal = fun i => endpt (A.row i) := by funext; simp only [pathVal,k,if_true]
  rw [e] at b
  obtain ⟨i,l⟩ := A.reached k
  exact Position.closedAgain c b (congrArg D.path.ofOld A.stopRoot)
    (fun j => A.under j) (fun s => A.mono s) ⟨i,congrArg D.path.ofOld l⟩

theorem recordNext {A : Request P T} (h : A.Carried m) :
    Recorded (D.includeOld A.alpha) (D.includeOld m) (D.includeOld A.stop)
      (fun i => D.includeOld (A.row i)) := by
  cases k : A.horizontal with
  | true => exact (D.horizontalNext h k).toRecorded
  | false =>
    have b := D.traces h.test
    have e : A.pathVal = fun i => root (A.row i) := by
      funext; simp only [pathVal,k,Bool.false_eq_true,if_false]
    rw [e,← A.stopRoot] at b
    exact Position.openAgain (D.record h) b (congrArg D.path.ofOld A.fullA)
      (congrArg D.path.ofOld (h.active k)) (fun j => A.under j)

theorem carry {A : Request P T} (h : A.Carried m) :
    (D.out.send A).Carried (D.out.high.run m) := by
  refine ⟨?_,?_,D.out.allowed.mpr h.accepts,?_,fun i => D.out.high.mono (h.includes i),
    ?_,?_,D.trackNext h⟩
  · intro k; rw [D.out.active,D.out.upper,h.active k]
  · intro k; rw [D.out.stop,D.out.active,D.out.upper,h.horizontal k]
  · rw [D.out.stop,←h.aligns,D.out.prod h.accepts]; rfl
  · rw [D.out.stop]; exact (D.recordNext h).exactAt
  rw [D.out.stop]
  exact fun k => (D.horizontalNext h k).parents

/-- All previous markers for this request meet the new one at precisely
the stop. Other requests still have their full records, by carry. -/
theorem repeatable :
    ∃ m : D.New, (D.out.send D).Carried m ∧
      ∀ w, D.Carried w → Join m (D.out.high.run w) (D.out.send D).stop := by
  obtain ⟨m,b,t⟩ := D.insert
  exact ⟨m,b,fun _ h => b.separate (D.carry h) (D.cross t h)⟩

end Request


namespace Pass
variable (u : Pass P Q)
structure OldBelow : Prop where
  low : ∀ {x y}, y ≤ u.low.run x → ∃ z, y = u.low.run z
  high : ∀ {p q}, q ≤ u.high.run p → ∃ w, q = u.high.run w

theorem noChange (s : u.OldBelow) {A : Request P T} {m : P} (h : A.Carried m) :
    (u.send A).Carried (u.high.run m) := by
  refine ⟨?_,?_,u.allowed.mpr h.accepts,?_,fun i => u.high.mono (h.includes i),?_,?_,?_⟩
  · intro k; rw [u.active,u.upper,h.active k]
  · intro k; rw [u.stop,u.active,u.upper,h.horizontal k]
  · rw [u.stop,←h.aligns,u.prod h.accepts]; rfl
  · intro f a b
    obtain ⟨x,rfl⟩ := s.high (p := A.alpha) a
    obtain ⟨j,k,l⟩ := h.profile x (u.high.cmp.mp a) (fun i z => b i (u.high.mono z))
    exact ⟨_,u.high.keep k,by rw [u.stop,u.active,u.active,l]⟩
  · intro k f a b
    obtain ⟨x,rfl⟩ := s.high (p := A.alpha) a
    obtain ⟨j,t,l⟩ := h.strong k x (u.high.cmp.mp a) (fun i z => b i (u.high.mono z))
    exact ⟨_,u.high.keep t,by rw [u.stop,u.upper,u.upper,l]⟩
  change Trace (endpt (u.high.run A.alpha)) _ _ _
  rw [u.stop,u.upper,u.upper,u.upper]
  refine ⟨fun k => h.test.apart (u.low.cmp.mp k),?_⟩
  intro x r l a b c
  obtain ⟨v,rfl⟩ := s.low l
  obtain ⟨w,d,e,f⟩ := u.low.refine a b
  obtain ⟨i,k⟩ := h.test.early (u.low.cmp.mp l) d e (fun k => c (trans (u.low.mono k) f))
  exact ⟨i,by rw [u.atPath]; exact u.low.mono k⟩

end Pass

namespace Attachment
open MergerWords
variable {I : Type 1} [Joins T] (D : Attachment I P T)

def out := Padded.out P D.Child

theorem noNew : D.out.OldBelow := ⟨fun k => Word.noDivisors k,fun k => Padded.previous k⟩

theorem carry {A : Request P T} {m : P} (h : A.Carried m) :
    (D.out.send A).Carried (D.out.high.run m) := D.out.noChange D.noNew h

end Attachment
end
end DiagramStage

#print axioms DiagramStage.Request.repeatable
#print axioms DiagramStage.Request.carry
#print axioms DiagramStage.Attachment.carry
