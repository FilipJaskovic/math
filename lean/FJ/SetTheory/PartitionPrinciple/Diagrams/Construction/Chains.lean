import FJ.SetTheory.PartitionPrinciple.Diagrams.Construction.ChildLayer

/-!
A chain stores the old component and a finite sequence of new
components up to the endpoint. Every earlier component is complete.
Extra parts of the active root are stored separately later.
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

inductive Chain (P L : Type 1) where
  | one (p : P)
  | step (a : Chain P L) (x : L)

namespace Chain
variable {a b c w : Chain P L} {p q : P} {x y : L}

def finish : Chain P L → Word T K
  | one p => .old (endpt p)
  | step a x => .step (finish a) (tip x)

def level : Chain P L → Word T K
  | one p => .old (root p)
  | step a x => .step (finish a) (last x)

def Good : Chain P L → Prop
  | one _ => True
  | step a _ => Good a ∧ level a = finish a

theorem bound (a : Chain P L) : finish a ≤ level a := by
  cases a with
  | one p => exact Word.oldLE.mpr (System.bound p)
  | step _ x => exact Word.stepLE.mpr (ChildLayer.bound x)

theorem ranks (a : Chain P L) : (level a).rank = (finish a).rank := by
  cases a <;> rfl

inductive Under : Chain P L → Chain P L → Prop where
  | first {p q : P} : p ≤ q → Under (one p) (one q)
  | layer {a : Chain P L} {x y : L} : x ≤ y → Under (step a x) (step a y)
  | earlier {a b : Chain P L} {x : L} : Under a b → Under a (step b x)

namespace Under

theorem self (a : Chain P L) : Under a a := by
  cases a with
  | one => exact first Order.rfl
  | step => exact layer Order.rfl

theorem toNext (h : Under a b) (k : Under b c) : Under a c := by
  induction k generalizing a with
  | first l =>
    cases h with
    | first m => exact first (trans m l)
  | layer l =>
    cases h with
    | layer m => exact layer (trans m l)
    | earlier m => exact earlier m
  | earlier _ ih => exact earlier (ih h)

theorem ends (h : Under a b) : a.finish ≤ b.finish := by
  induction h with
  | first k => exact Word.oldLE.mpr (System.hor k)
  | layer k => exact Word.stepLE.mpr (ChildLayer.hor k)
  | @earlier a b x _ ih =>
    exact trans ih (leIff.mpr ⟨Word.step 1 (tip x),by rw [Word.stepAct,mulOne]; rfl⟩)

theorem up (h : Under a b) (s : Good b) : a.level ≤ b.level := by
  induction h with
  | first k => exact Word.oldLE.mpr (System.active k)
  | layer k => exact Word.stepLE.mpr (ChildLayer.active k)
  | @earlier a b x _ ih =>
    have r := ih s.1
    rw [s.2] at r
    exact trans r (leIff.mpr ⟨Word.step 1 (last x),by rw [Word.stepAct,mulOne]; rfl⟩)

theorem exactOf (h : Under a b) (k : Under b a) : a = b := by
  have l := Nat.le_antisymm (Word.rankLe h.ends) (Word.rankLe k.ends)
  cases h with
  | first e =>
    cases k with
    | first u => rw [Order.antisymm e u]
  | layer e =>
    cases k with
    | layer u => rw [Order.antisymm e u]
    | earlier u =>
      have m := Word.rankLe u.ends
      simp only [finish,Word.rank] at m
      omega
  | earlier e =>
    have m := Word.rankLe e.ends
    simp only [finish,Word.rank] at l
    omega

end Under

instance order : Order (Chain P L) where
  le := Under
  rfl := Under.self _
  trans := Under.toNext
  antisymm := Under.exactOf

theorem firstLe : (one p : Chain P L) ≤ one q ↔ p ≤ q :=
  ⟨by intro h; cases h with | first l => exact l, Under.first⟩

theorem layerLe : step a x ≤ step a y ↔ x ≤ y := by
  constructor
  · intro h
    cases h with
    | layer k => exact k
    | earlier k =>
      have l := Word.rankLe k.ends
      simp only [finish,Word.rank] at l
      omega
  exact Under.layer

theorem before (h : a ≤ step b x) (m : a.finish.rank ≤ b.finish.rank) : a ≤ b := by
  cases h with
  | earlier k => exact k
  | layer =>
    simp only [finish,Word.rank] at m
    omega

theorem previous (h : a ≤ step b x) (m : a.finish.rank = (step b x).finish.rank) :
    ∃ y, a = step b y ∧ y ≤ x := by
  cases h with
  | layer k => exact ⟨_,rfl,k⟩
  | earlier k =>
    have l := Word.rankLe k.ends
    simp only [finish,Word.rank] at m
    omega


theorem initial (a : Chain P L) : one System.identity ≤ a := by
  induction a with
  | one p => exact Under.first (System.initial _)
  | step a x ih => exact Under.earlier ih

theorem leFinish (h : a ≤ b) : a.finish ≤ b.finish := Under.ends h
theorem leLevel (h : a ≤ b) (k : b.Good) : a.level ≤ b.level := Under.up h k

theorem horizontal (h : a ≤ b) (e : b.finish = a.finish) :
    ((∃ p q, a = one p ∧ b = one q ∧ p ≤ q ∧ endpt q = endpt p) ∨
     (∃ u x y, a = step u x ∧ b = step u y ∧ x ≤ y ∧ tip y = tip x)) := by
  cases h with
  | first k => exact Or.inl ⟨_,_,rfl,rfl,k,Word.old.inj e⟩
  | layer k => exact Or.inr ⟨_,_,_,rfl,rfl,k,(Word.step.inj e).2⟩
  | earlier k =>
    have t := Word.rankLe k.ends
    rw [←e,finish,Word.rank] at t
    omega

theorem vertical (h : a ≤ b) (k : a ≤ c) (e : b.finish = a.finish)
    (l : b.level ≤ c.level) (m : Good c) : b ≤ c := by
  induction k generalizing b with
  | first v =>
    obtain ⟨_,_,f,rfl,u,t⟩ | ⟨_,_,_,f,_⟩ := horizontal h e
    · cases f
      exact Under.first (System.vertical u v t (Word.oldLE.mp l))
    cases f
  | layer v =>
    obtain ⟨_,_,f,_⟩ | ⟨_,_,_,f,rfl,u,t⟩ := horizontal h e
    · cases f
    cases f
    exact Under.layer (ChildLayer.vertical u v t (Word.stepLE.mp l))
  | @earlier x y z k ih =>
    have d : b.level.rank ≤ y.finish.rank := by
      rw [ranks,e]
      exact Word.rankLe k.ends
    have s := Word.beforeStep (c := last z) l d
    rw [←m.2] at s
    exact Under.earlier (ih h e s m.1)

theorem oneJoin {r : P} (h : Join p q r) :
    Join (one p : Chain P L) (one q) (one r) := by
  refine ⟨Under.first h.left,Under.first h.right,?_⟩
  intro w l k
  induction w with
  | one x => exact Under.first (h.least (firstLe.mp l) (firstLe.mp k))
  | step v z ih =>
    exact Under.earlier (ih (before l (Nat.zero_le _)) (before k (Nat.zero_le _)))

theorem stepJoin {z : L} (h : Join x y z) :
    Join (step a x) (step a y) (step a z) := by
  refine ⟨Under.layer h.left,Under.layer h.right,?_⟩
  intro w l k
  induction w with
  | one p => have m := Word.rankLe (leFinish l); cases m
  | step v t ih =>
    by_cases m : (step a x).finish.rank ≤ v.finish.rank
    · exact Under.earlier (ih (before l m) (before k m))
    have s := Word.rankLe (leFinish l)
    have e : (step a x).finish.rank = (step v t).finish.rank := by
      simp only [finish,Word.rank] at s m ⊢
      omega
    obtain ⟨_,r,u⟩ := previous l e
    cases r
    exact Under.layer (h.least u (layerLe.mp k))

theorem byOrder (h : Under a b) : Join a b b := ⟨h,Order.rfl,fun _ l => l⟩

theorem inter (l : a ≤ w) (k : b ≤ w) (s : Good w) :
    ∃ c, Good c ∧ Join a b c ∧ Join a.finish b.finish c.finish := by
  induction w generalizing a b with
  | one p =>
    cases l with
    | first g =>
      cases k with
      | first f =>
        obtain ⟨r,h,t⟩ := System.joins ⟨_,g,f⟩
        exact ⟨one r,trivial,oneJoin h,Word.keepJoin t⟩
  | step v t ih =>
    cases l with
    | layer g =>
      cases k with
      | layer f =>
        obtain ⟨r,h,z⟩ := ChildLayer.joins ⟨_,g,f⟩
        exact ⟨step v r,s,stepJoin h,Word.layerJoin z⟩
      | earlier f =>
        rename_i x
        have h := Under.earlier (x := x) f
        exact ⟨step v x,s,(byOrder h).symm,(trivialJoin h.ends).symm⟩
    | earlier g =>
      cases k with
      | layer f =>
        rename_i x
        have h := Under.earlier (x := x) g
        exact ⟨step v x,s,byOrder h,trivialJoin h.ends⟩
      | earlier f => exact ih g f s.1
end Chain
end
end DiagramStage
#print axioms DiagramStage.Chain.inter
#print axioms DiagramStage.Chain.vertical
