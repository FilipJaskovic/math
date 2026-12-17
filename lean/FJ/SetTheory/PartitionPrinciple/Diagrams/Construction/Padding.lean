import FJ.SetTheory.PartitionPrinciple.Diagrams.Construction.Splice

/-!
An activation root can extend beyond the last component used in
a word. Store a chain up to its endpoint and the actual activation
root. If both terminate in the same layer, that root is already
recorded in the final component of the chain.
-/
namespace DiagramStage
open LiftedProbe HorizontalProbe HorizontalWords MergerWords
open DiagramStage.System (endpt root fits)
open ChildLayer (tip last)
open Action (push)
open Monoid
open Order (trans)
noncomputable section

variable {P T L K : Type 1} [Monoid T] [Action T K] [Order P] [Mul P] [System P T] [ChildLayer L P T K]

section
variable {x y z : Word T K}
structure Extra (x y : Word T K) : Prop where
  le : x ≤ y
  before : ∀ {z}, z ≤ y → z.rank ≤ x.rank → z ≤ x

theorem Extra.self (x : Word T K) : Extra x x := ⟨Order.rfl,fun k _ => k⟩

theorem Extra.exact (k : Extra y z) (m : y.rank = z.rank) : y = z :=
  Order.antisymm k.le (k.before Order.rfl (Nat.le_of_eq m.symm))

theorem Extra.mul (k : Extra y z) (x : Word T K) : Extra (x*y) (x*z) := by
  have a := (cancelLe x).mpr k.le
  refine ⟨a,?_⟩
  intro r l t
  rcases Nat.lt_or_eq_of_le t with m|m
  · exact Word.earlier l a m
  obtain ⟨w,rw,yw,wz,s⟩ := Word.commonLevel l a m
  obtain ⟨u,rfl⟩ := leIff.mp (trans (append x y) yw)
  apply trans rw
  have q : u.rank ≤ y.rank := by
    rw [Word.rankProduct] at s m
    omega
  exact (cancelLe x).mpr (k.before ((cancelLe x).mp wz) q)

theorem Extra.cancel (k : Extra (x*y) (x*z)) : Extra y z := by
  refine ⟨(cancelLe x).mp k.le,?_⟩
  intro w l t
  apply (cancelLe x).mp
  apply k.before ((cancelLe x).mpr l)
  rw [Word.rankProduct,Word.rankProduct]
  exact Nat.add_le_add_left t _

theorem Extra.exists (h : x ≤ y) :
    ∃ w, x ≤ w ∧ w.rank = x.rank ∧ Extra w y := by
  induction y with
  | old t =>
    have e := Nat.eq_zero_of_le_zero (Word.rankLe h)
    exact ⟨_,h,e.symm,Extra.self _⟩
  | step v t ih =>
    by_cases l : x.rank ≤ v.rank
    · obtain ⟨w,k,r,g⟩ := ih (Word.beforeStep h l)
      refine ⟨w,k,r,⟨trans g.le (leIff.mpr ⟨Word.step 1 t,by rw [Word.stepAct,mulOne]⟩),?_⟩⟩
      intro u m n
      have p := Nat.le_trans n (Nat.le_trans (Nat.le_of_eq r) l)
      exact g.before (Word.beforeStep m p) n
    have e := Word.rankLe h
    refine ⟨_,h,?_,Extra.self _⟩
    simp only [Word.rank] at e ⊢
    omega
end

namespace Chain
variable {a : Chain P L} {d : Word T K}

theorem raise (s : Good a) (l : a.level ≤ d) (k : d.rank = a.level.rank) :
    ∃ b, Good b ∧ a ≤ b ∧ b.finish = a.finish ∧ b.level = d := by
  obtain ⟨u,rfl⟩ := Word.sameRank l k.symm
  cases a with
  | one p =>
    obtain ⟨q,h,e,t⟩ := System.restrictTo (p := p) (append _ u)
    exact ⟨one q,trivial,Under.first h,congrArg Word.old e,congrArg Word.old t⟩
  | step a x =>
    obtain ⟨y,h,e,t⟩ := ChildLayer.restrictTo (x := x) (Action.order.mpr ⟨u,rfl⟩)
    exact ⟨step a y,s,Under.layer h,congrArg (Word.step _) e,congrArg (Word.step _) t⟩

end Chain

structure Padded (P L : Type 1) [Order P] [Mul P] [System P T] [ChildLayer L P T K] where
  main : Chain P L
  valid : main.Good
  root : Word T K
  pad : Extra main.level root

namespace Padded
variable {a b c w : Padded P L} {p q : P} {x y : L} {d e : Word T K}

def finish (a : Padded P L) := a.main.finish

theorem bound (a : Padded P L) : a.finish ≤ a.root := trans a.main.bound a.pad.le

theorem ext (k : a.main = b.main) (l : a.root = b.root) : a = b := by
  cases a; cases b; cases k; cases l; rfl

instance order : Order (Padded P L) where
  le x y := x.main ≤ y.main ∧ x.root ≤ y.root
  rfl := ⟨Order.rfl,Order.rfl⟩
  trans h k := ⟨trans h.1 k.1,trans h.2 k.2⟩
  antisymm h k := ext (Order.antisymm h.1 k.1) (Order.antisymm h.2 k.2)

theorem vertical (h : a ≤ b) (l : a ≤ c) (e : b.finish = a.finish)
    (m : b.root ≤ c.root) : b ≤ c := by
  have s : b.main.level.rank ≤ c.main.level.rank := by
    rw [Chain.ranks,Chain.ranks,show b.main.finish = a.main.finish from e]
    exact Word.rankLe (Chain.leFinish l.1)
  exact ⟨Chain.vertical h.1 l.1 e (c.pad.before (trans b.pad.le m) s) c.valid,m⟩

def bare {u : Chain P L} (k : u.Good) : Padded P L :=
  ⟨u,k,u.level,Extra.self _⟩

theorem lower {u : Chain P L} (s : u.Good) (k : u ≤ a.main) : bare s ≤ a :=
  ⟨k,trans (Chain.leLevel k a.valid) a.pad.le⟩

theorem raise (k : a.root ≤ d) : ∃ b, a ≤ b ∧ b.finish = a.finish ∧ b.root = d := by
  obtain ⟨w,h,r,s⟩ := Extra.exists (trans a.pad.le k)
  obtain ⟨b,t,g,l,m⟩ := Chain.raise a.valid h r
  subst w
  exact ⟨⟨b,t,d,s⟩,⟨g,k⟩,l,rfl⟩

variable [Joins T]

theorem intersections (h : a ≤ w) (k : b ≤ w) :
    ∃ c, Join a b c ∧ Join a.finish b.finish c.finish := by
  obtain ⟨u,s,r,p⟩ := Chain.inter h.1 k.1 w.valid
  obtain ⟨v,t⟩ := Word.joined h.2 k.2
  have base : bare s ≤ w := lower s (r.least h.1 k.1)
  obtain ⟨z,q⟩ := Word.joined base.2 (t.least h.2 k.2)
  obtain ⟨c,l,e,m⟩ := raise q.left
  refine ⟨c,⟨⟨trans r.left l.1,trans (trans t.left q.right) (leOfEq m.symm)⟩,
    ⟨trans r.right l.1,trans (trans t.right q.right) (leOfEq m.symm)⟩,?_⟩,?_⟩
  · intro d g f
    have i : bare s ≤ d := lower s (r.least g.1 f.1)
    exact vertical l i e (trans (leOfEq m) (q.least i.2 (t.least g.2 f.2)))
  rw [e]
  exact p
end Padded
end
end DiagramStage
#print axioms DiagramStage.Padded.intersections
