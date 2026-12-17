import FJ.SetTheory.PartitionPrinciple.Diagrams.Construction.Chains

/-!
To multiply two chains, continue the final component of the first
by the old component of the second, then append the remaining ones.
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

namespace Chain
variable {a b c w : Chain P L} {p q : P} {x y : L}

def graft : Chain P L → P → Chain P L
  | one p, q => one (p*q)
  | step a x, q => step a (ChildLayer.act x q)

def splice (a : Chain P L) : Chain P L → Chain P L
  | one q => a.graft q
  | step b y => step (a.splice b) y

def Fits (a b : Chain P L) := a.level ≤ a.finish * b.level

theorem stepFits : Fits a (step b x) ↔ a.level ≤ a.finish * b.finish := by
  change a.level ≤ Word.step (a.finish * b.finish) (last x) ↔ _
  constructor
  · intro h
    apply Word.beforeStep h
    rw [ranks,Word.rankProduct]
    exact Nat.le_add_right _ _
  · intro h
    exact trans h (leIff.mpr ⟨Word.step 1 (last x),by rw [Word.stepAct,mulOne]⟩)

theorem drop (k : Good (step b x)) : Fits a (step b x) ↔ Fits a b := by
  rw [stepFits,show b.finish = b.level from k.2.symm]
  rfl

theorem fitsOld : Fits (one p : Chain P L) (one q) ↔ fits p q := Word.oldLE

theorem fitsLayer : Fits (step a x) (one p) ↔ last x ≤ push (tip x) (root p) :=
  Word.stepLE

theorem goodGraft (s : Good a) (p : P) : Good (graft a p) := by
  cases a with
  | one => trivial
  | step => exact s

theorem endGraft (h : Fits a (one p)) : (graft a p).finish = a.finish * Word.old (endpt p) := by
  cases a with
  | one => exact congrArg Word.old (System.mulEnd (fitsOld.mp h))
  | step => exact congrArg (Word.step _) (ChildLayer.actEnd (fitsLayer.mp h))

theorem rootGraft (h : Fits a (one p)) : (graft a p).level = a.finish * Word.old (root p) := by
  cases a with
  | one => exact congrArg Word.old (System.mulRoot (fitsOld.mp h))
  | step => exact congrArg (Word.step _) (ChildLayer.actRoot (fitsLayer.mp h))

theorem endSplice (h : Fits a b) (s : Good b) :
    (a.splice b).finish = a.finish * b.finish := by
  induction b with
  | one p => exact endGraft h
  | step b y ih =>
    rw [splice,finish,ih ((drop s).mp h) s.1]
    rfl

theorem rootSplice (h : Fits a b) (s : Good b) :
    (a.splice b).level = a.finish * b.level := by
  cases b with
  | one p => exact rootGraft h
  | step b y =>
    rw [splice,level,endSplice ((drop s).mp h) s.1]
    rfl

theorem goodSplice (h : Fits a b) (u : Good a) (s : Good b) : Good (a.splice b) := by
  induction b with
  | one p => exact goodGraft u p
  | step b y ih =>
    have t := (drop s).mp h
    exact ⟨ih t s.1,(rootSplice t s.1).trans
      ((congrArg (a.finish * ·) s.2).trans (endSplice t s.1).symm)⟩

theorem left (h : Fits a b) (s : Good b) : a ≤ a.splice b := by
  induction b with
  | one p =>
    cases a with
    | one => exact Under.first (System.extend (fitsOld.mp h))
    | step => exact Under.layer (ChildLayer.extend (fitsLayer.mp h))
  | step b y ih => exact Under.earlier (ih ((drop s).mp h) s.1)

theorem factor (h : a ≤ b) (s : Good b) :
    ∃ u, Good u ∧ Fits a u ∧ b = a.splice u := by
  induction h with
  | first l =>
    obtain ⟨p,v,rfl⟩ := System.divide l
    exact ⟨one p,trivial,fitsOld.mpr v,rfl⟩
  | layer l =>
    obtain ⟨p,v,rfl⟩ := ChildLayer.divide l
    exact ⟨one p,trivial,fitsLayer.mpr v,rfl⟩
  | @earlier a b x l ih =>
    obtain ⟨u,g,t,rfl⟩ := ih s.1
    have k : Good (step u x) := by
      have q := s.2
      rw [rootSplice t g,endSplice t g] at q
      exact ⟨g,Monoid.cancel q⟩
    exact ⟨step u x,k,(drop k).mpr t,rfl⟩


theorem afterSplice (h : Fits a b) (s : Good b) :
    Fits (a.splice b) c ↔ Fits b c := by
  unfold Fits
  rw [rootSplice h s,endSplice h s,assoc,cancelLe]

theorem longFits (h : Fits a b) (k : Fits b c) (s : Good c) :
    Fits a (b.splice c) := by
  unfold Fits
  rw [rootSplice k s]
  exact trans h ((cancelLe _).mpr k)

theorem graftBoth (h : Fits a (one p)) (k : fits p q)
    (l : Fits a (one (p*q))) : (a.graft p).graft q = a.graft (p*q) := by
  cases a with
  | one => exact congrArg one (System.assoc (fitsOld.mp h) k (fitsOld.mp l)).2
  | step => exact congrArg (step _) (ChildLayer.assoc (fitsLayer.mp h) k (fitsLayer.mp l))

theorem associative (h : Fits a b) (k : Fits b c) (s : Good c) :
    (a.splice b).splice c = a.splice (b.splice c) := by
  induction c with
  | one p =>
    cases b with
    | one => exact graftBoth h (fitsOld.mp k) (longFits h k s)
    | step => rfl
  | step c x ih => exact congrArg (step · x) (ih ((drop s).mp k) s.1)

theorem len (h : Fits a b) (s : Good b) :
    (a.splice b).finish.rank = a.finish.rank + b.finish.rank := by
  rw [endSplice h s,Word.rankProduct]

theorem graftCancel (h : Fits a (one p)) (k : Fits a (one q))
    (e : a.graft p = a.graft q) : p = q := by
  cases a with
  | one => exact System.cancel (fitsOld.mp h) (fitsOld.mp k) (one.inj e)
  | step =>
    have l := (step.inj e).2
    exact Order.antisymm
      ((ChildLayer.order (fitsLayer.mp h) (fitsLayer.mp k)).mp (leOfEq l))
      ((ChildLayer.order (fitsLayer.mp k) (fitsLayer.mp h)).mp (leOfEq l.symm))

theorem cancel (h : Fits a b) (k : Fits a c) (s : Good b) (t : Good c)
    (e : a.splice b = a.splice c) : b = c := by
  induction b generalizing c with
  | one =>
    cases c with
    | one => exact congrArg one (graftCancel h k e)
    | step =>
      have u := len h s
      rw [e,len k t,finish,finish,Word.rank,Word.rank] at u
      omega
  | step b y ih =>
    cases c with
    | one =>
      have u := len h s
      rw [e,len k t,finish,finish,Word.rank,Word.rank] at u
      omega
    | step c z =>
      obtain ⟨d,rfl⟩ := step.inj e
      exact congrArg (step · y) (ih ((drop s).mp h) ((drop t).mp k) s.1 t.1 d)

theorem cancelOrder (h : Fits a b) (k : Fits a c) (u : Good a) (s : Good b) (t : Good c) :
    a.splice b ≤ a.splice c ↔ b ≤ c := by
  constructor
  · intro l
    obtain ⟨q,w,m,e⟩ := factor l (goodSplice k u t)
    have z := (afterSplice h s).mp m
    rw [associative h z w] at e
    rw [cancel k (longFits h z w) t (goodSplice z s w) e]
    exact left z w
  intro l
  obtain ⟨q,w,m,rfl⟩ := factor l t
  rw [←associative h m w]
  exact left ((afterSplice h s).mpr m) w

theorem sameGraft (h : a ≤ b) (e : b.finish = a.finish)
    (k : Fits a (one p)) (l : Fits b (one p)) : a.graft p = b.graft p := by
  obtain ⟨_,_,rfl,rfl,h,g⟩ | ⟨_,_,_,rfl,rfl,h,g⟩ := horizontal h e
  · exact congrArg one (System.sameLeft h g (fitsOld.mp k) (fitsOld.mp l))
  exact congrArg (step _) (ChildLayer.sameLeft h g (fitsLayer.mp k) (fitsLayer.mp l))

theorem sameSplice (h : a ≤ b) (e : b.finish = a.finish) (s : Good c)
    (k : Fits a c) (l : Fits b c) : a.splice c = b.splice c := by
  induction c with
  | one => exact sameGraft h e k l
  | step c x ih => exact congrArg (step · x) (ih s.1 ((drop s).mp k) ((drop s).mp l))

theorem unit (a : Chain P L) : (one System.identity).splice a = a := by
  induction a with
  | one p => exact congrArg one (System.unit _)
  | step a x ih => exact congrArg (step · x) ih

end Chain
end
end DiagramStage
#print axioms DiagramStage.Chain.cancelOrder
#print axioms DiagramStage.Chain.associative
