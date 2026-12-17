import FJ.SetTheory.PartitionPrinciple.Diagrams.Construction.Inclusions

/-! The initial system. Horizontal positions are powers of one
generator. A cut x at a root y carries a unique lift. -/
namespace DiagramStage
open LiftedProbe HorizontalProbe HorizontalWords
open Order (trans)
open DiagramStage.System (endpt root fits)
noncomputable section


namespace Initial
structure Power : Type 1 where
  n : Nat

theorem Power.ext {a b : Power} (e : a.n = b.n) : a = b := by cases a; cases b; cases e; rfl

instance monoid : Monoid Power where
  le x y := x.n ≤ y.n
  rfl := Nat.le_refl _
  trans := Nat.le_trans
  antisymm a b := Power.ext (Nat.le_antisymm a b)
  one := ⟨0⟩
  mul a b := ⟨a.n+b.n⟩
  oneMul a := Power.ext (Nat.zero_add a.n)
  mulOne _ := rfl
  assoc a b c := Power.ext (Nat.add_assoc a.n b.n c.n)
  leIff := by
    intro x y
    refine ⟨fun a => ⟨⟨y.n-x.n⟩,Power.ext (Nat.add_sub_of_le a).symm⟩,?_⟩
    rintro ⟨z,rfl⟩
    exact Nat.le_add_right _ _
  cancel k := Power.ext (Nat.add_left_cancel (congrArg Power.n k))

def maximum (x y : Power) : Power := ⟨max x.n y.n⟩

theorem join (x y : Power) : Join x y (maximum x y) :=
  ⟨Nat.le_max_left _ _,Nat.le_max_right _ _,fun p q => Nat.max_le.mpr ⟨p,q⟩⟩

instance joins : Joins Power := ⟨fun {_ _} _ => ⟨_,join _ _⟩⟩

structure Cut where
  atX : Power
  atY : Power
  legal : atX ≤ atY

theorem Cut.ext {a b : Cut} (e : a.atX = b.atX) (f : a.atY = b.atY) : a = b := by
  cases a; cases b; cases e; cases f; rfl

instance ordered : Order Cut where
  le p q := p.atX ≤ q.atX ∧ p.atY ≤ q.atY
  rfl := ⟨Order.rfl,Order.rfl⟩
  trans h k := ⟨trans h.1 k.1,trans h.2 k.2⟩
  antisymm h k := Cut.ext (Order.antisymm h.1 k.1) (Order.antisymm h.2 k.2)

instance : Mul Cut where
  mul p q := ⟨p.atX*q.atX,p.atX*q.atY,(cancelLe _).mpr q.legal⟩

def element (x : Power) : Cut := ⟨x,x,Order.rfl⟩

def joinAt (p q : Cut) : Cut := ⟨maximum p.atX q.atX, maximum p.atY q.atY,
  (join _ _).least (trans p.legal (join _ _).left) (trans q.legal (join _ _).right)⟩

theorem both (p q : Cut) : Join p q (joinAt p q) :=
  ⟨⟨(join _ _).left,(join _ _).left⟩,⟨(join _ _).right,(join _ _).right⟩,
    fun h k => ⟨(join _ _).least h.1 k.1,(join _ _).least h.2 k.2⟩⟩

instance system : System Cut Power where
  endpt := Cut.atX
  root := Cut.atY
  bound p := p.legal
  hor h := h.1
  active h := h.2
  vertical _ h e l := ⟨trans (leOfEq e) h.1,l⟩
  identity := element 1
  top := rfl
  base := rfl
  initial _ := ⟨initial _,initial _⟩
  unit _ := Cut.ext (Monoid.oneMul _) (Monoid.oneMul _)
  restrictTo := fun {p d} k =>
    ⟨⟨_,d,trans p.legal k⟩,⟨Order.rfl,k⟩,rfl,rfl⟩
  mulEnd _ := rfl
  mulRoot _ := rfl
  extend _ := ⟨append _ _,by assumption⟩
  divide := by
    intro a c k
    let b : Cut := ⟨div k.1,div (trans a.legal k.2),(cancelLe a.atX).mp (by
      rw [mulDiv,mulDiv]; exact c.legal)⟩
    refine ⟨b,?_,Cut.ext (mulDiv k.1).symm (mulDiv (trans a.legal k.2)).symm⟩
    change a.atY ≤ a.atX * div (trans a.legal k.2)
    rw [mulDiv]; exact k.2
  order := fun {p q r} _ _ => and_congr (cancelLe p.atX) (cancelLe p.atX)
  sameLeft _ h _ _ := Cut.ext (congrArg (· * _) h.symm) (congrArg (· * _) h.symm)
  assoc := by
    intro p q r _ h _
    exact ⟨trans ((cancelLe p.atX).mpr h) (leOfEq (Monoid.assoc _ _ _).symm),
      Cut.ext (Monoid.assoc _ _ _) (Monoid.assoc _ _ _)⟩
  joins := fun {p q} _ => ⟨_,both p q,join _ _⟩

def E := element ⟨1⟩
theorem proper : endpt E ≠ 1 := fun k => Nat.noConfusion (congrArg Power.n k)
theorem full : root E = endpt E := rfl
end Initial
end
end DiagramStage

#print axioms DiagramStage.Initial.system
