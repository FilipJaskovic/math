import FJ.SetTheory.PartitionPrinciple.Diagrams.Construction.Initial

/-! With just one sort, a cut is determined by its horizontal endpoints.
The interval category allows the two constructions to share the stage recursion. -/
namespace DiagramStage
open LiftedProbe HorizontalProbe HorizontalWords
open Order (trans)
open DiagramStage.System (endpt root fits source)
noncomputable section
namespace Construction.Plain
variable {P T : Type 1} [Monoid T] [Order P] [Mul P] [System P T]


structure Interval (T : Type 1) [Monoid T] where
  atX : T
  atY : T
  legal : atX ≤ atY

namespace Interval

theorem ext {a b : Interval T} (e : a.atX = b.atX) (f : a.atY = b.atY) : a = b := by
  cases a; cases b; cases e; cases f; rfl

instance ordered : Order (Interval T) where
  le p q := p.atX ≤ q.atX ∧ p.atY ≤ q.atY
  rfl := ⟨Order.rfl,Order.rfl⟩
  trans h k := ⟨trans h.1 k.1,trans h.2 k.2⟩
  antisymm h k := ext (Order.antisymm h.1 k.1) (Order.antisymm h.2 k.2)

instance : Mul (Interval T) where
  mul p q := ⟨p.atX*q.atX,p.atX*q.atY,(cancelLe _).mpr q.legal⟩

def element (x : T) : Interval T := ⟨x,x,Order.rfl⟩

theorem together {a b c : Interval T} (j : Join a.atX b.atX c.atX)
    (k : Join a.atY b.atY c.atY) : Join a b c :=
  ⟨⟨j.left,k.left⟩,⟨j.right,k.right⟩,fun h l => ⟨j.least h.1 l.1,k.least h.2 l.2⟩⟩

variable [Joins T]
instance system : System (Interval T) T where
  endpt := Interval.atX
  root := Interval.atY
  bound p := p.legal
  hor h := h.1
  active h := h.2
  vertical _ h e l := ⟨trans (leOfEq e) h.1,l⟩
  identity := element 1
  top := rfl
  base := rfl
  initial _ := ⟨initial _,initial _⟩
  unit _ := ext (Monoid.oneMul _) (Monoid.oneMul _)
  restrictTo := fun {p d} k =>
    ⟨⟨_,d,trans p.legal k⟩,⟨Order.rfl,k⟩,rfl,rfl⟩
  mulEnd _ := rfl
  mulRoot _ := rfl
  extend _ := ⟨append _ _,by assumption⟩
  divide := by
    intro a c k
    let b : Interval T := ⟨div k.1,div (trans a.legal k.2),(cancelLe a.atX).mp (by
      rw [mulDiv,mulDiv]; exact c.legal)⟩
    refine ⟨b,?_,ext (mulDiv k.1).symm (mulDiv (trans a.legal k.2)).symm⟩
    change a.atY ≤ a.atX * div (trans a.legal k.2)
    rw [mulDiv]; exact k.2
  order := fun {p q r} _ _ => and_congr (cancelLe p.atX) (cancelLe p.atX)
  sameLeft _ h _ _ := ext (congrArg (· * _) h.symm) (congrArg (· * _) h.symm)
  assoc := by
    intro p q r _ h _
    exact ⟨trans ((cancelLe p.atX).mpr h) (leOfEq (Monoid.assoc _ _ _).symm),
      ext (Monoid.assoc _ _ _) (Monoid.assoc _ _ _)⟩
  joins := by
    rintro a b ⟨z,l,r⟩
    obtain ⟨x,h⟩ := Joins.inter ⟨_,l.1,r.1⟩
    obtain ⟨y,k⟩ := Joins.inter ⟨_,l.2,r.2⟩
    let c : Interval T := ⟨x,y,h.least (trans a.legal k.left) (trans b.legal k.right)⟩
    exact ⟨c,together (c:=c) h k,h⟩

end Interval

structure Simple (P : Type 1) {T : Type 1} [Monoid T] [Order P] [Mul P] [System P T] : Prop where
  reflects : ∀ {x y : P}, endpt x ≤ endpt y → root x ≤ root y → x ≤ y
  full : ∀ t : T, ∃ x : P, endpt x = t ∧ root x = t

theorem basic : Simple Initial.Cut :=
  ⟨fun h k => ⟨h,k⟩,fun t => ⟨Initial.element t,rfl,rfl⟩⟩

theorem simple [Joins T] : Simple (Interval T) :=
  ⟨fun h k => ⟨h,k⟩,fun t => ⟨Interval.element t,rfl,rfl⟩⟩

def collapse (p : P) : Interval T := ⟨endpt p,root p,System.bound p⟩

theorem monotone {p q : P} (h : p ≤ q) : collapse p ≤ collapse q :=
  ⟨System.hor h,System.active h⟩

theorem collapse_mul {p q : P} (h : fits p q) :
    collapse (p*q) = collapse p * collapse q :=
  Interval.ext (System.mulEnd h) (System.mulRoot h)

theorem Simple.interval (d : Simple P) {x y : T} (h : x ≤ y) :
    ∃ a : P, endpt a = x ∧ root a = y := by
  obtain ⟨p,t,w⟩ := d.full x
  obtain ⟨q,_,g,e⟩ := System.restrictTo (p:=p) (trans (leOfEq w) h)
  exact ⟨q,g.trans t,e⟩

end Construction.Plain
end
end DiagramStage
