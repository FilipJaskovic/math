import FJ.SetTheory.PartitionPrinciple.Forcing.Ground.CardinalBound
import FJ.SetTheory.PartitionPrinciple.Cardinals.Successor
import FJ.SetTheory.PartitionPrinciple.Models.Consequences.GroundWidth
import FJ.SetTheory.PartitionPrinciple.Models.Consequences.FirstUncountable

/-! The chain condition bounds the possible inverse values of every
supported injection. No enumeration of all tests at the size of the
diagram is required for this preservation argument. -/
namespace DiagramStage.Construction
open LiftedProbe (Order)
open HorizontalProbe (Monoid)
open DiagramStage.System (source endpt root)
open DiagramForcing DiagramSelection LocalClasses
open Ground (Above)
noncomputable section

variable [ArraySize] {μ N : Type 1} [DiagramStage.Index μ] [Columns μ]

open CountableGround.Closure
namespace Setup
variable {S : Setup μ N}
namespace Suborder

namespace Frame
variable {R : Frame S}

open CountableGround Event SymmetricTree Tree Name Event.Stage
open ProductName SymmetricTree.Stock
variable {e : State R.D R.I} {p q : R.D} {i j : R.I}

open Material Material.Cardinals
open Material.Language (pair pair_eq)
namespace Old
variable {A B L : Type 1}


variable {m : R.P} {x : R.Point}

def valueAt (x : R.Point) (a : A) (b : B) :=
  R.run.basis.mem (Tree.pair none (digit a) (digit b)) x

theorem fixedAt (k : fixes p x) (a : A) (b : B) :
    Ground.Invariant p (valueAt x a b) := by
  intro g t m v
  have j : move g (Tree.pair none (digit (C:=R.C) a) (digit b)) ≈ₜ
      Tree.pair none (digit a) (digit b) := by
    rw [move_pair]
    exact pair_match (move_constant _ _) (move_constant _ _)
  exact ((atoms R.ground ArraySize.K).mem_move atoms_move j (k g t)).mpr v

def fork (x : R.Point) (A B : Type 1) (m : R.P) :=
  ∃ (a a' : A) (b : B), a ≠ a' ∧ (valueAt x a b).holds m ∧ (valueAt x a' b).holds m

def lost (x : R.Point) (A B : Type 1) (m : R.P) :=
  ∃ a : A, ∀ t, m ≤ t → ∀ b : B, ¬(valueAt x a b).holds t

def inverseAt (x : R.Point) (m : R.P) (b : B) (a : A) (c : Bin R.I) :=
  ∃ t : R.P, m ≤ t ∧ t.dia = m.dia ∧ t.bits = c ∧ (valueAt x a b).holds t

theorem functionalAt (v : ∀ t, m ≤ t → ¬fork x A B t) :
    Bits.Functional (inverseAt (A:=A) (B:=B) x m) := by
  rintro b a a' _ _ ⟨s,g,j,rfl,u⟩ ⟨t,_,i,rfl,w⟩ h
  obtain ⟨l,y⟩ := Marked.mergeBoth (show s.dia ≤ m.dia by rw [j]; exact Order.rfl)
    (show t.dia ≤ m.dia by rw [i]; exact Order.rfl) h
  exact Classical.byContradiction fun n => v _ (Order.trans g l)
    ⟨a,a',b,n,Value.stronger _ l u,Value.stronger _ y w⟩

theorem breakAt [Capacity L] (r : Size L ArraySize.K) (t : ¬Size B A)
    (n : ¬Size L A) (u : R.names.old x) :
    Event.dense (fun m : R.P => fork x A B m ∨ lost x A B m) := by
  intro z
  obtain ⟨m,b,_,g⟩ := fullSupport u z
  by_cases d : ∃ w, m ≤ w ∧ fork x A B w
  · obtain ⟨w,i,h⟩ := d
    exact ⟨_,Order.trans b i,.inl h⟩
  have y : Bits.Functional (inverseAt (A:=A) (B:=B) x m) := functionalAt (fun w i f => d ⟨w,i,f⟩)
  obtain ⟨a,w⟩ := y.misses r t n
  refine ⟨m,b,.inr ⟨a,?_⟩⟩
  intro s l j v
  have c := (Marked.space R.ground ArraySize.K).decide
    (Ground.bareBelow l.dia) (fixedAt g a j) v
  exact w ⟨j,_,Marked.restrict s m,Marked.restrict_le l,rfl,rfl,c⟩

def defect (x : R.Point) (A B : Type 1) (e : State R.D R.I) :=
  ∃ m, (R.run.filter e).seen m ∧
    ((∃ (a a' : A) (b : B), has e a ∧ has e a' ∧ has e b ∧ a ≠ a' ∧
        (valueAt x a b).holds m ∧ (valueAt x a' b).holds m) ∨
      ∃ a : A, has e a ∧ ∀ t, m ≤ t → ∀ b : B, ¬(valueAt x a b).holds t)

theorem defects [Capacity L] (R : Frame S) (r : Size L ArraySize.K) (t : ¬Size B A)
    (n : ¬Size L A) :
    Possible (fun e => ∀ x, Used R.names e x → defect x A B e) := by
  apply liftName
  intro x u
  have k (m : R.P) (v : fork x A B m) : Possible (fun e : State R.D R.I =>
      ∃ (a a' : A) (b : B), has e a ∧ has e a' ∧ has e b ∧ a ≠ a' ∧
        (valueAt x a b).holds m ∧ (valueAt x a' b).holds m) := by
    obtain ⟨a,a',b,c⟩ := v
    apply ((Possible.haveAt a).and ((Possible.haveAt a').and (Possible.haveAt b))).map
    exact fun _ w => ⟨a,a',b,w.1,w.2.1,w.2.2,c⟩
  apply ((R.run.meet _ (breakAt r t n u)).and
    (Possible.each fun m : R.P => (Possible.given (k m)).and
      (Possible.given fun v : lost x A B m => Possible.choose v))).map
  rintro e ⟨⟨m,a,b,v|v⟩,g⟩
  · exact ⟨_,b,.inl ((g m a).1 v)⟩
  exact ⟨_,b,.inr ((g m a).2 v)⟩

theorem readAt (h : Good R e) (s : ListTest R.C A e) (t : ListTest R.C B e)
    (u : Used R.names e x) {a : A} {b : B} (i : has e a) (j : has e b) :
    SymmetricTree.Basis.reads (R.run.filter e) (valueAt x a b) ↔
      edge (h.read.see x) (h.read.num a) (h.read.num b) := by
  have w := h.read.tag s.toDigits i
  have f := h.read.tag t.toDigits j
  refine (h.read.belongs (w.pair f h.read.shape) u).trans ?_
  rw [h.read.two w f]
  exact Iff.rfl

/-- Every ground cardinal above the chain bound survives. B can be any
smaller type, even when its countable power is strictly larger. -/
theorem preserves [Capacity L] (R : Frame S) (r : Size L ArraySize.K) (t : ¬Size B A)
    (n : ¬Size L A) :
    Possible (fun e => ∀ h : Good R e, ∀ [Sets (R.V e)], ¬carrier h A ≼ carrier h B) := by
  apply ((defects R r t n).and ((listTest R.C A).and (listTest R.C B))).map
  rintro e ⟨d,s,l⟩ h _ ⟨z,_,v⟩
  obtain ⟨x,u,rfl⟩ := h.read.total z
  obtain ⟨m,c,⟨a,a',b,i,i',j,k,f,g⟩|⟨a,i,w⟩⟩ := d x u
  · have y := (readAt h s l u i j).mp ⟨m,c,f⟩
    have y' := (readAt h s l u i' j).mp ⟨m,c,g⟩
    exact k (h.read.num_inj s.toDigits i i' (v.inj y y'))
  obtain ⟨z,y⟩ := v.apply ((h.read.hasNumber s _).mpr ⟨_,i,rfl⟩)
  obtain ⟨b,j,rfl⟩ := (h.read.hasNumber l _).mp (v.dst y)
  obtain ⟨m',c',g⟩ := (readAt h s l u i j).mpr y
  obtain ⟨p,_,b₁,b₂⟩ := (R.run.filter e).common _ _ c c'
  exact w p b₁ b (Value.stronger _ b₂ g)

theorem nextAbove [Capacity L] (R : Frame S) (r : Size L ArraySize.K) (b : Size A L) :
    Possible (fun e => ∀ h : Good R e, ∀ [Sets (R.V e)] [Base (R.V e)],
      NextOrdinal (carrier h A) (successor h A)) := by
  apply ((preserves R r (AboveSize.tooLarge A) (fun z => AboveSize.tooLarge A (b.under z))).and
    ((transitiveNext R A).and ((next R A).and ((transfer R A).and
      (listTest R.C (AboveSize A)))))).map
  rintro _ ⟨p,t,v,j,l⟩ h _ _
  refine ⟨t h,?_,?_,fun f => p h ((j h).fwd.trans f),
    (show WO (carrier h (AboveSize A)) from ⟨_,h.read.order l⟩).down (j h).bwd,
    fun _ k b => v.bound h k b⟩
  · intro x d
    obtain ⟨i,m,rfl⟩ := (v.mem h _).mp d
    exact transitiveNum h v.rank.toDigits (v.keep _ m)
  intro x d
  obtain ⟨i,m,rfl⟩ := (v.mem h _).mp d
  exact v.segment i m h _ fun _ => (members h v.rank.toDigits (v.keep i m) _).mp

theorem nextOrdinal [Capacity A] (R : Frame S) (r : Size A ArraySize.K) :
    Possible (fun e => ∀ h : Good R e, ∀ [Sets (R.V e)] [Base (R.V e)],
      NextOrdinal (carrier h A) (successor h A)) :=
  nextAbove R r (Size.same A)

end Old

end Frame
end Suborder
end Setup
end
end DiagramStage.Construction
