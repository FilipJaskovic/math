import FJ.SetTheory.PartitionPrinciple.Diagrams.Merger
import FJ.SetTheory.PartitionPrinciple.Diagrams.Extension

/-!
A horizontal merger. A prescription is already an equivalence
relation. For a pair of copies that meet it specifies exactly one
common starting point and identifies equal right factors from there.
The quotient forms a right set, on which we build the new monoid.
-/
namespace MergerWords
open LiftedProbe HorizontalProbe HorizontalWords DiagramMerger
open Order (trans)
open Monoid

variable {T I K : Type 1} [Monoid T]

class Action (T : outParam (Type 1)) (K : Type 1) [Monoid T] extends Order K where
  push : K → T → K
  identity : ∀ x, push x 1 = x
  applyTwice : ∀ x u v, push (push x u) v = push x (u*v)
  free : ∀ {x u v}, push x u = push x v → u = v
  order : ∀ {x y}, x ≤ y ↔ ∃ u, y = push x u
  inter : ∀ {x y : K}, Compatible x y → ∃ z, Join x y z

structure Prescription (I T : Type 1) [Monoid T] where
  eqv : Setoid (I × T)
  inside : ∀ {i x y}, eqv.r (i,x) (i,y) → x = y
  meet : ∀ {i j x y}, eqv.r (i,x) (j,y) → ∃ a b, ∀ u v,
    (eqv.r (i,u) (j,v) ↔ ∃ w, u = a*w ∧ v = b*w)

namespace Prescription
variable (D : Prescription I T)

abbrev Space := Quotient D.eqv
def atPoint (i : I) (x : T) : D.Space := Quotient.mk D.eqv (i,x)

theorem equal {i j : I} {x y : T} :
    D.atPoint i x = D.atPoint j y ↔ D.eqv.r (i,x) (j,y) :=
  ⟨Quotient.exact,fun h => Quotient.sound (s := D.eqv) (a := (i,x)) (b := (j,y)) h⟩

theorem continueOn {i j : I} {x y : T} (e : D.atPoint i x = D.atPoint j y) (v : T) :
    D.atPoint i (x*v) = D.atPoint j (y*v) := by
  obtain ⟨a,b,h⟩ := D.meet (D.equal.mp e)
  obtain ⟨w,rfl,rfl⟩ := (h x y).mp (D.equal.mp e)
  exact D.equal.mpr ((h _ _).mpr ⟨w*v,assoc _ _ _,assoc _ _ _⟩)

def move (k : D.Space) (u : T) : D.Space :=
  Quotient.lift (fun p => D.atPoint p.1 (p.2*u))
    (fun _ _ h => D.continueOn (D.equal.mpr h) _) k

def layer : Layer I T D.Space where
  atPoint i x k := D.atPoint i x = k
  cover k := by
    induction k using Quotient.inductionOn with
    | _ p => exact ⟨p.1,p.2,rfl⟩
  faithful h k := D.inside (D.equal.mp (h.trans k.symm))
  single h k := h.symm.trans k
  complete _ _ := ⟨_,rfl⟩
  continueAcross := by
    rintro i j a b c x y u v rfl h
    obtain ⟨w,rfl⟩ := leIff.mp h
    exact ⟨b*w,D.continueOn (v.trans u.symm) w,append _ _⟩

theorem starts {i j : I} {u : D.Space} (h : D.layer.inside i u) (k : D.layer.inside j u) :
    ∃ v, D.layer.Start i j v := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,hy⟩ := k
  obtain ⟨a,b,g⟩ := D.meet (D.equal.mp (hx.trans hy.symm))
  have t := D.equal.mpr ((g a b).mpr ⟨1,(mulOne _).symm,(mulOne _).symm⟩)
  refine ⟨D.atPoint i a,⟨a,rfl⟩,⟨b,t.symm⟩,?_⟩
  rintro v ⟨z,s⟩ ⟨w,r⟩
  obtain ⟨c,ac,_⟩ := (g z w).mp (D.equal.mp (s.trans r.symm))
  exact ⟨i,a,z,rfl,s,leIff.mpr ⟨c,ac⟩⟩

variable [Joins T]
def projection : Projection D.layer D.layer where
  old := id
  project := id
  respects h := h
  monotone h := h
  oldJoins h := by
    obtain ⟨j,p⟩ := Joins.inter h
    exact ⟨j,p,p⟩
  starts h k := by
    obtain ⟨a,g⟩ := D.starts h k
    exact ⟨a,g,g⟩

instance action : Action T D.Space where
  toOrder := D.layer.order
  push := D.move
  identity x := by
    induction x using Quotient.inductionOn with
    | _ p =>
      change D.atPoint p.1 (p.2*1) = D.atPoint p.1 p.2
      rw [mulOne]
  applyTwice x u v := by
    induction x using Quotient.inductionOn with
    | _ p => exact congrArg (D.atPoint p.1) (assoc p.2 u v)
  free := by
    intro x u v
    induction x using Quotient.inductionOn with
    | _ p =>
      intro e
      exact cancel (D.inside ((D.equal (i := p.1) (j := p.1) (x := p.2*u) (y := p.2*v)).mp e))
  order := by
    intro x y
    change D.layer.below x y ↔ _
    constructor
    · rintro ⟨i,a,c,rfl,rfl,h⟩
      obtain ⟨v,rfl⟩ := leIff.mp h
      exact ⟨v,rfl⟩
    · rintro ⟨v,rfl⟩
      induction x using Quotient.inductionOn with
      | _ p => exact ⟨p.1,p.2,p.2*v,rfl,rfl,append _ _⟩
  inter := by
    letI := D.layer.order
    rintro x y ⟨w,xw,yw⟩
    obtain ⟨j,h,_⟩ := D.projection.joined xw yw
    exact ⟨j,h.left,h.right,h.least⟩

end Prescription

inductive Word (T K : Type 1) where
  | old (x : T)
  | step (w : Word T K) (z : K)

namespace Word
variable [Action T K]
open Action (push)

def rank : Word T K → Nat
  | old _ => 0
  | step w _ => (rank w).succ

def act : Word T K → T → Word T K
  | old x,y => old (x*y)
  | step u z,y => step u (push z y)

def product (u : Word T K) : Word T K → Word T K
  | old y => act u y
  | step v z => step (product u v) z

instance mul : Mul (Word T K) := ⟨product⟩
instance one : One (Word T K) := ⟨old 1⟩

variable {x y : T} {u v w z : Word T K}

theorem oldAct (u : Word T K) (x : T) : u * old x = act u x := rfl
theorem stepAct (u v : Word T K) (z : K) : u * step v z = step (u*v) z := rfl

theorem rankAct (u : Word T K) (x : T) : rank (act u x) = rank u := by
  cases u <;> rfl

theorem rankProduct (u v : Word T K) : rank (u*v) = rank u + rank v := by
  induction v with
  | old x => exact rankAct u x
  | step v z ih => rw [stepAct,rank,ih]; rfl

omit [Monoid T] [Action T K] in
theorem rankZero (h : rank u = 0) : ∃ x, u = old x := by
  cases u with
  | old x => exact ⟨x,rfl⟩
  | step => contradiction

theorem repeated (u : Word T K) (x y : T) : act (act u x) y = act u (x*y) := by
  cases u with
  | old z => exact congrArg old (assoc z x y)
  | step w z => exact congrArg (step w) (Action.applyTwice z x y)

theorem actionCancel (h : act u x = act u y) : x = y := by
  cases u with
  | old z => exact cancel (old.inj h)
  | step w z => exact Action.free (step.inj h).2

theorem oneL (u : Word T K) : 1*u = u := by
  induction u with
  | old x => exact congrArg old (oneMul x)
  | step v z ih => rw [stepAct,ih]

theorem oneR (u : Word T K) : u*1 = u := by
  cases u with
  | old x => exact congrArg old (mulOne x)
  | step v z => exact congrArg (step v) (Action.identity z)

theorem actProduct (u v : Word T K) (y : T) : act (u*v) y = u * act v y := by
  cases v with
  | old x => exact repeated u x y
  | step => rfl

theorem productAssoc (u v w : Word T K) : u*v*w = u*(v*w) := by
  induction w with
  | old y => exact actProduct u v y
  | step w z ih => rw [stepAct,stepAct,stepAct,ih]

theorem productCancel (h : u*v = u*w) : v = w := by
  have a : rank v = rank w := by
    have k := congrArg rank h
    rw [rankProduct,rankProduct] at k
    exact Nat.add_left_cancel k
  induction v generalizing w with
  | old x =>
    obtain ⟨y,rfl⟩ := rankZero a.symm
    exact congrArg old (actionCancel (u := u) h)
  | step v z ih =>
    cases w with
    | old => contradiction
    | step w k =>
      rw [stepAct,stepAct] at h
      obtain ⟨e,rfl⟩ := step.inj h
      rw [ih e (Nat.succ.inj a)]

theorem conical (h : v*w = 1) : v = 1 := by
  have k := congrArg rank h
  rw [rankProduct] at k
  change rank v + rank w = 0 at k
  obtain ⟨x,rfl⟩ := rankZero (u := v) (by omega)
  obtain ⟨y,rfl⟩ := rankZero (u := w) (by omega)
  have e : x*y = 1 := old.inj h
  exact congrArg old (proper e)

instance monoid : Monoid (Word T K) where
  le u v := ∃ w, v = u*w
  leIff := Iff.rfl
  oneMul := oneL
  mulOne := oneR
  assoc := productAssoc
  cancel := productCancel
  rfl := ⟨1,(oneR _).symm⟩
  trans := by
    rintro x y z ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨a*b,productAssoc _ _ _⟩
  antisymm := by
    rintro x y ⟨a,rfl⟩ ⟨b,k⟩
    have z : x*(a*b) = x*1 :=
      (productAssoc _ _ _).symm.trans (k.symm.trans (oneR x).symm)
    rw [conical (productCancel z)]
    exact (oneR x).symm

theorem rankLe (h : u ≤ v) : rank u ≤ rank v := by
  obtain ⟨z,rfl⟩ := leIff.mp h
  rw [rankProduct]
  exact Nat.le_add_right _ _

theorem sameRank (h : u ≤ v) (e : rank u = rank v) : ∃ x, v = act u x := by
  obtain ⟨z,rfl⟩ := leIff.mp h
  rw [rankProduct] at e
  obtain ⟨x,rfl⟩ := rankZero (u := z) (by omega)
  exact ⟨x,rfl⟩

theorem oldLE : (old x : Word T K) ≤ old y ↔ x ≤ y := by
  constructor
  · intro h
    obtain ⟨v,e⟩ := sameRank h rfl
    exact leIff.mpr ⟨v,old.inj e⟩
  · intro h
    obtain ⟨v,rfl⟩ := leIff.mp h
    exact leIff.mpr ⟨old v,rfl⟩

theorem noDivisors (h : u ≤ old x) : ∃ a, u = old a :=
  rankZero (Nat.eq_zero_of_le_zero (rankLe h))

theorem stepLE {a c : K} : step u a ≤ step u c ↔ a ≤ c := by
  constructor
  · intro h
    obtain ⟨v,e⟩ := sameRank h rfl
    exact Action.order.mpr ⟨v,(step.inj e).2⟩
  · intro h
    obtain ⟨v,rfl⟩ := Action.order.mp h
    exact leIff.mpr ⟨old v,rfl⟩

/-- An earlier layer of a word is fixed under continuation. -/
theorem beforeStep {c : K} (h : u ≤ step v c) (m : rank u ≤ rank v) : u ≤ v := by
  obtain ⟨w,e⟩ := leIff.mp h
  cases w with
  | old x =>
    have k := congrArg rank e
    rw [rank,oldAct,rankAct] at k
    omega
  | step w z => exact leIff.mpr ⟨w,(step.inj e).1⟩

theorem earlier (h : u ≤ w) (k : v ≤ w) (m : rank u < rank v) :
    u ≤ v := by
  obtain ⟨w,rfl⟩ := leIff.mp k
  induction w with
  | old x =>
    cases v with
    | old => contradiction
    | step v c =>
      have q := beforeStep (v := v) (c := push c x) h (Nat.le_of_lt_succ m)
      obtain ⟨z,rfl⟩ := leIff.mp q
      exact leIff.mpr ⟨step z c,rfl⟩
  | step w c ih =>
    refine ih ?_ (append _ _)
    rw [stepAct] at h
    exact beforeStep h (Nat.le_trans (Nat.le_of_lt m) (rankLe (append v _)))

theorem commonLevel (h : u ≤ w) (k : v ≤ w) (m : rank u = rank v) :
    ∃ z, u ≤ z ∧ v ≤ z ∧ z ≤ w ∧ rank z = rank u := by
  induction w with
  | old x =>
    have q := rankLe h
    exact ⟨_,h,k,Order.rfl,(Nat.eq_zero_of_le_zero q).symm⟩
  | step w c ih =>
    by_cases a : rank u ≤ rank w
    · obtain ⟨z,hz,kz,zw,e⟩ := ih (beforeStep h a) (beforeStep k (m ▸ a))
      obtain ⟨r,rfl⟩ := leIff.mp zw
      exact ⟨z,hz,kz,leIff.mpr ⟨step r c,rfl⟩,e⟩
    · have l := rankLe h
      rw [rank] at l
      exact ⟨_,h,k,Order.rfl,show (rank w).succ = rank u by omega⟩

theorem keepJoin {z : T} (j : Join x y z) : Join (old x : Word T K) (old y) (old z) := by
  refine ⟨oldLE.mpr j.left,oldLE.mpr j.right,?_⟩
  intro w h k
  obtain ⟨r,xr,yr,rw,m⟩ := commonLevel h k rfl
  obtain ⟨_,rfl⟩ := rankZero m
  exact trans (oldLE.mpr (j.least (oldLE.mp xr) (oldLE.mp yr))) rw

theorem layerJoin {x y z : K} (j : Join x y z) :
    Join (step u x) (step u y) (step u z) := by
  refine ⟨stepLE.mpr j.left,stepLE.mpr j.right,?_⟩
  intro w h k
  obtain ⟨r,xr,yr,rw,m⟩ := commonLevel h k rfl
  obtain ⟨a,rfl⟩ := sameRank xr m.symm
  exact trans (stepLE.mpr (j.least (stepLE.mp xr) (stepLE.mp yr))) rw

variable [Joins T]
theorem joined (h : u ≤ w) (k : v ≤ w) : ∃ r, Join u v r := by
  rcases Nat.lt_trichotomy (rank u) (rank v) with l | e | l
  · exact ⟨_,trivialJoin (earlier h k l)⟩
  · obtain ⟨r,ur,vr,_,m⟩ := commonLevel h k e
    obtain ⟨a,ra⟩ := sameRank ur m.symm
    obtain ⟨c,rc⟩ := sameRank vr (e.symm.trans m.symm)
    cases u with
    | old x =>
      obtain ⟨y,rfl⟩ := rankZero e.symm
      subst r
      obtain ⟨_,j⟩ := Joins.inter ⟨_,oldLE.mp ur,oldLE.mp vr⟩
      exact ⟨_,keepJoin j⟩
    | step u x =>
      cases v with
      | old => contradiction
      | step v y =>
        have same := (step.inj (ra.symm.trans rc)).1
        subst v r
        obtain ⟨_,j⟩ := Action.inter ⟨_,stepLE.mp ur,stepLE.mp vr⟩
        exact ⟨_,layerJoin j⟩
  · exact ⟨_,(trivialJoin (earlier k h l)).symm⟩

instance joins : Joins (Word T K) where
  inter h := let ⟨_,a,b⟩ := h; joined a b

end Word
namespace Prescription
open Word
variable [Joins T] (D : Prescription I T) {i j : I}

def first (i : I) : Word T D.Space := step (old 1) (D.atPoint i 1)

theorem placed (i : I) (x : T) : D.first i * old x = step (old 1) (D.atPoint i x) := by
  change step (old 1) (D.atPoint i (1*x)) = _
  rw [oneMul]

/-- A meeting in a later layer descends to the prescribed meeting in
the first layer. The suffix word beyond that meeting is identical. -/
theorem overlap (u v : Word T D.Space) :
    D.first i * u = D.first j * v ↔ ∃ x y, D.eqv.r (i,x) (j,y) ∧
      ∃ w : Word T D.Space, u = old x * w ∧ v = old y * w := by
  constructor
  · intro h
    have k : rank u = rank v := by
      have a := congrArg rank h
      rw [rankProduct,rankProduct] at a
      exact Nat.add_left_cancel a
    induction u generalizing v with
    | old x =>
      obtain ⟨y,rfl⟩ := rankZero k.symm
      rw [D.placed,D.placed] at h
      exact ⟨x,y,D.equal.mp (step.inj h).2,1,(mulOne _).symm,(mulOne _).symm⟩
    | step u z ih =>
      cases v with
      | old => contradiction
      | step v t =>
        rw [stepAct,stepAct] at h
        obtain ⟨e,rfl⟩ := step.inj h
        obtain ⟨x,y,a,w,rfl,rfl⟩ := ih _ e (Nat.succ.inj k)
        exact ⟨x,y,a,step w z,rfl,rfl⟩
  · rintro ⟨x,y,t,w,rfl,rfl⟩
    rw [←assoc,←assoc,D.placed,D.placed,D.equal.mpr t]

end Prescription
end MergerWords

#print axioms MergerWords.Prescription.action
#print axioms MergerWords.Word.noDivisors
#print axioms MergerWords.Word.keepJoin
#print axioms MergerWords.Word.joins

#print axioms MergerWords.Prescription.overlap
