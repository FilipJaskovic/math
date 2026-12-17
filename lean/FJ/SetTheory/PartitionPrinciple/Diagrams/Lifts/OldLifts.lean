import FJ.SetTheory.PartitionPrinciple.Diagrams.Origin
import FJ.SetTheory.PartitionPrinciple.Diagrams.Path

/-!
Old arrows at arbitrary new roots, including in translated intervals.
An arrow is a quotient of old positions rather than a choice of a
particular representative. Equality can first appear on restriction.
The system used as input is the previous diagram category.
-/
namespace LiftedIntervals
open HorizontalProbe LiftedProbe DiagramAlignments OldStages
open Monoid Cones Data
open Order (trans)

local instance mode (H : Type 1) [Monoid H] [Step H] : Horizontal H :=
  ProbeOrigin.mode H

/-- Basic laws of the old category. Only products whose roots fit matter.
The identity is the position of the full diagram in itself. -/
class Original (P : Type 1) (H : outParam (Type 1)) [Monoid H] [Step H] [Data P H]
    extends OldSystem P H where
  idP : P
  horId : hor idP = 1
  actId : act idP = 1
  unit : ∀ p, idP * p = p
  start : ∀ p, idP ≤ p
  range : ∀ (p : P), hor p ≤ act p
  oldStep : ∀ (p : P), Step.prior (hor p)
  extendsLeft : ∀ {p q : P}, Fits p q → p ≤ p*q
  cancelOrder : ∀ {p u v : P}, Fits p u → Fits p v → (p*u ≤ p*v ↔ u ≤ v)
  compose : ∀ {p b u : P}, Fits p b → Fits b u → Fits p (b*u) →
    Fits (p*b) u ∧ (p*b)*u = p*(b*u)

variable {P H : Type 1} [Monoid H] {d : H}

/-- P fixes the choice of the base category on the cuts. -/
structure Cut (P : Type 1) {H : Type 1} [Monoid H] (d : H) where
  val : H
  bound : val ≤ d

namespace Cut
theorem ext {x y : Cut P d} (e : x.val = y.val) : x = y := by
  cases x; cases y; cases e; rfl

instance : Order (Cut P d) where
  le x y := x.val ≤ y.val
  rfl := Order.rfl
  trans := Order.trans
  antisymm := fun a b => ext (Order.antisymm a b)

def first (P : Type 1) (d : H) : Cut P d := ⟨1,initial _⟩

noncomputable def tail (x : Cut P d) : H := HorizontalWords.div x.bound

theorem rest (x : Cut P d) : x.val * x.tail = d :=
  HorizontalWords.mulDiv x.bound

theorem step {x y : Cut P d} {a : H} (h : x.val * a = y.val) :
    x.tail = a * y.tail := by
  apply cancel (x := x.val)
  rw [←assoc,h,rest,rest]

theorem via (x : Cut P d) {a : H} : a ≤ x.tail ↔ x.val * a ≤ d := by
  simpa only [rest] using (cancelLe x.val (u := a) (v := x.tail)).symm

end Cut

variable [Step H] [Data P H] [Original P H]
variable {x y z w : Cut P d} {p q r s : P}

structure Describes (x y : Cut P d) (p : P) : Prop where
  endpt : x.val * hor p = y.val
  root : act p ≤ x.tail

abbrev Raw (x y : Cut P d) := {p : P // Describes x y p}

def related (x y : Cut P d) : Setoid (Raw x y) where
  r p q := divAt x.tail p.val q.val ∧ divAt x.tail q.val p.val
  iseqv := by
    constructor
    · intro a
      exact ⟨divRefl a.property.root, divRefl a.property.root⟩
    · exact fun h => h.symm
    · exact fun h k => ⟨OldStages.divTrans h.1 k.1, OldStages.divTrans k.2 h.2⟩

abbrev Lift (x y : Cut P d) := Quotient (related x y)

def lift (h : Describes x y p) : Lift x y := Quotient.mk (related x y) ⟨p,h⟩

def At (f : Lift x y) (p : P) : Prop := ∃ h : Describes x y p, f = lift h

theorem ofLift (h : Describes x y p) : At (lift h) p := ⟨h,rfl⟩

namespace At
variable {f g : Lift x y} {l : Lift y z}

theorem valid (h : At f p) : Describes x y p := h.choose

theorem someRep (f : Lift x y) : ∃ p, At f p := by
  induction f using Quotient.inductionOn with
  | _ a => exact ⟨_,a.property,rfl⟩

theorem unique (h : At f p) (k : At g p) : f = g := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := k
  rfl

theorem iff (h : At f p) (k : At g q) : f = g ↔ divAt x.tail p q := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := k
  constructor
  · exact fun e => (Quotient.exact e).1
  · intro t
    have eq : hor p = hor q := cancel (a.endpt.trans b.endpt.symm)
    have rt := divAtIff.mpr ⟨leOfEq eq.symm,
      let ⟨v,hp,hq,hv⟩ := (divAtIff.mp t).2; ⟨v,hq,hp,hv⟩⟩
    exact Quotient.sound (s := related x y) (a := ⟨p,a⟩) (b := ⟨q,b⟩) ⟨t,rt⟩

theorem extend (h : At f p) (pq : p ≤ q) (eq : hor q = hor p) (r : act q ≤ x.tail) :
    At f q := by
  have a : Describes x y q := ⟨by rw [eq,h.valid.endpt],r⟩
  exact ⟨a,(iff h (ofLift a)).mpr ⟨q,pq,Order.rfl,rfl,r⟩⟩

end At


namespace At
variable {f g : Lift x y} {l : Lift y z} {n : Lift x z}

theorem atRoot (h : At f p) {a : H} (old : Step.prior a)
    (pa : act p ≤ a) (ax : a ≤ x.tail) :
    ∃ q, At f q ∧ p ≤ q ∧ hor q = hor p ∧ act q = a := by
  obtain ⟨u,pu,e,au⟩ := OldSystem.extend (p := p) old pa
  exact ⟨u,h.extend pu e (trans (leOfEq au) ax),pu,e,au⟩

theorem joint (a : At f p) (b : At f q) :
    ∃ r, At f r ∧ p ≤ r ∧ q ≤ r ∧ hor r = hor p ∧ hor r = hor q := by
  obtain ⟨r,pr,qr,ep,eq,dr⟩ :=
    atStage.mp ⟨(iff a b).mp rfl,(iff b a).mp rfl⟩
  exact ⟨r,a.extend pr ep dr,pr,qr,ep,eq⟩

/-- Raise only the second root. Both bounds for this enlargement
are in the old monoid, whose join exists below the interval root. -/
theorem prepare (a : At f p) (b : At l q) :
    ∃ r, At l r ∧ q ≤ r ∧ Fits p r := by
  obtain ⟨u,ou,e⟩ := Step.quotient (Original.oldStep p) (OldSystem.original p)
    (Original.range p)
  have k : u ≤ y.tail := by
    apply (cancelLe (hor p)).mp
    rw [←e,←Cut.step a.valid.endpt]
    exact a.valid.root
  obtain ⟨v,j⟩ := Horizontal.join ⟨y.tail,k,b.valid.root⟩
  obtain ⟨r,c,t,_,d⟩ := b.atRoot (Horizontal.oldJoin j ou (OldSystem.original q))
    j.right (j.least k b.valid.root)
  refine ⟨r,c,t,?_⟩
  unfold Fits
  rw [d,e]
  exact (cancelLe _).mpr j.left

theorem compatible (a : At f p) (l : Lift y z) :
    ∃ q, At l q ∧ Fits p q := by
  obtain ⟨_,b⟩ := someRep l
  obtain ⟨v,h,_,k⟩ := prepare a b
  exact ⟨v,h,k⟩

theorem product (a : At f p) (b : At l q) (h : Fits p q) :
    Describes x z (p*q) := by
  constructor
  · rw [horProduct h,←assoc,a.valid.endpt,b.valid.endpt]
  · rw [actProduct h,Cut.step a.valid.endpt]
    exact (cancelLe _).mpr b.valid.root

theorem agrees (a : At f p) (b : At l q) (h : Fits p q)
    (c : At f r) (e : At l s) (k : Fits r s) :
    divAt x.tail (p*q) (r*s) := by
  obtain ⟨u,fu,pu,ru,up,ur⟩ := joint a c
  obtain ⟨v,lv,qv,sv,_,_⟩ := joint b e
  obtain ⟨w,lw,vw,uw⟩ := prepare fu lv
  have pw : Fits p w := by
    unfold Fits
    rw [←up]
    exact trans (active pu) uw
  have rw' : Fits r w := by
    unfold Fits
    rw [←ur]
    exact trans (active ru) uw
  have h1 : p*q ≤ u*w := by
    rw [←sameLeft pu up pw uw]
    exact (Original.cancelOrder h pw).mpr (trans qv vw)
  have h2 : r*s ≤ u*w := by
    rw [←sameLeft ru ur rw' uw]
    exact (Original.cancelOrder k rw').mpr (trans sv vw)
  exact ⟨u*w,h1,h2,cancel ((product fu lw uw).endpt.trans (product c e k).endpt.symm),
    (product fu lw uw).root⟩

end At

theorem productExists (f : Lift x y) (g : Lift y z) :
    ∃ u : Lift x z, ∀ {p q}, At f p → At g q → Fits p q → At u (p*q) := by
  obtain ⟨p,a⟩ := At.someRep f
  obtain ⟨q,b,k⟩ := At.compatible a g
  refine ⟨lift (a.product b k),?_⟩
  intro r s c e h
  exact ⟨c.product e h,(At.iff (ofLift (a.product b k)) (ofLift (c.product e h))).mpr
    (At.agrees a b k c e h)⟩

noncomputable def comp (f : Lift x y) (g : Lift y z) : Lift x z :=
  Classical.choose (productExists f g)

theorem At.compAt {f : Lift x y} {g : Lift y z} (a : At f p) (b : At g q)
    (k : Fits p q) : At (comp f g) (p*q) :=
  (Classical.choose_spec (productExists f g)) a b k


theorem unitDesc (x : Cut P d) : Describes x x (Original.idP : P) := by
  constructor
  · rw [Original.horId,mulOne]
  · rw [Original.actId]; exact initial _

def ident (x : Cut P d) : Lift x x := lift (unitDesc x)

theorem At.unit (x : Cut P d) : At (ident x) (Original.idP : P) := ofLift _

theorem starts (p : P) : Fits Original.idP p := by
  unfold Fits
  rw [Original.actId]
  exact initial _

theorem compLeft (f : Lift x y) : comp (ident x) f = f := by
  obtain ⟨p,h⟩ := At.someRep f
  have a := (At.unit x).compAt h (starts p)
  rw [Original.unit] at a
  exact At.unique a h

theorem compRight (f : Lift x y) : comp f (ident y) = f := by
  obtain ⟨p,h⟩ := At.someRep f
  obtain ⟨q,g,k⟩ := h.compatible (ident y)
  have eq := (At.iff h (h.compAt g k))
  exact (eq.mpr ⟨p*q,Original.extendsLeft k,Order.rfl,rfl,(h.product g k).root⟩).symm

theorem only (f : Lift x x) : f = ident x := by
  obtain ⟨p,h⟩ := At.someRep f
  exact ((At.iff (At.unit x) h).mpr ⟨p,Original.start p,Order.rfl,rfl,h.valid.root⟩).symm

theorem compAssoc (f : Lift x y) (g : Lift y z) (h : Lift z w) :
    comp (comp f g) h = comp f (comp g h) := by
  obtain ⟨p,a⟩ := At.someRep f
  obtain ⟨q,b,pq⟩ := a.compatible g
  obtain ⟨r,c,qr⟩ := b.compatible h
  have pr : Fits p (q*r) := trans pq ((cancelLe _).mpr (active (Original.extendsLeft qr)))
  obtain ⟨t,e⟩ := Original.compose pq qr pr
  have A := (a.compAt b pq).compAt c t
  rw [e] at A
  exact A.unique (a.compAt (b.compAt c qr) pr)

/-- Join the two representatives of a product and cancel the same
first factor from this common vertical extension. -/
theorem compCancel {f : Lift x y} {g h : Lift y z} (e : comp f g = comp f h) : g = h := by
  obtain ⟨p,a⟩ := At.someRep f
  obtain ⟨q,b,pq⟩ := a.compatible g
  obtain ⟨r,c,pr⟩ := a.compatible h
  have A := a.compAt b pq
  rw [e] at A
  obtain ⟨u,hu,qu,ru,_,eu⟩ := At.joint A (a.compAt c pr)
  obtain ⟨v,pv,rfl⟩ := factor (trans (Original.extendsLeft pq) qu)
  have k := hu.valid.root
  rw [actProduct pv,Cut.step a.valid.endpt] at k
  rw [horProduct pv,horProduct pr] at eu
  exact (At.iff b c).mpr
    ⟨v,(Original.cancelOrder pq pv).mp qu,(Original.cancelOrder pr pv).mp ru,
     cancel eu,(cancelLe _).mp k⟩

theorem compFactor {f : Lift x y} {g : Lift x z} (a : At f p) (b : At g q) :
    (∃ v, g = comp f v) ↔ divAt x.tail p q := by
  constructor
  · rintro ⟨v,rfl⟩
    obtain ⟨r,c,k⟩ := a.compatible v
    exact OldStages.divTrans
      ⟨p*r,Original.extendsLeft k,Order.rfl,rfl,(a.product c k).root⟩
      ((At.iff (a.compAt c k) b).mp rfl)
  · rintro ⟨u,pu,qu,e,d'⟩
    have t := b.extend qu e d'
    obtain ⟨v,pv,rfl⟩ := factor pu
    have c : Describes y z v := by
      constructor
      · have m := t.valid.endpt
        rw [horProduct pv,←assoc,a.valid.endpt] at m
        exact m
      · rw [actProduct pv,Cut.step a.valid.endpt] at d'
        exact (cancelLe _).mp d'
    exact ⟨lift c,t.unique (a.compAt (ofLift c) pv)⟩


theorem compJoin (f : Lift x y) (g : Lift x z) (a : Lift y w) (b : Lift z w)
    (e : comp f a = comp g b) :
    ∃ (j : Cut P d) (l : Lift x j) (u : Lift y j) (v : Lift z j) (c : Lift j w),
      Join y z j ∧ l = comp f u ∧ l = comp g v ∧ comp f a = comp l c := by
  obtain ⟨p,hp⟩ := At.someRep f
  obtain ⟨q,hq⟩ := At.someRep g
  obtain ⟨t,ht⟩ := At.someRep (comp f a)
  have pt := (compFactor hp ht).mp ⟨a,rfl⟩
  have qt := (compFactor hq ht).mp ⟨b,e⟩
  obtain ⟨r,m,k⟩ := OldStages.solution Order.rfl pt qt
  have rm := (k.whereSuccess _ Order.rfl).mp ⟨t,pt,qt⟩
  have rd := trans k.root.right rm
  have bound := (Cut.via x).mp (trans (Original.range r) rd)
  let j : Cut P d := ⟨x.val * hor r,bound⟩
  have A : Describes x j r := ⟨rfl,rd⟩
  have l := ofLift A
  obtain ⟨pr,qr,t'⟩ := k.leastAt _ rm
  obtain ⟨u,eu⟩ := (compFactor hp l).mpr pr
  obtain ⟨v,ev⟩ := (compFactor hq l).mpr qr
  obtain ⟨c,ec⟩ := (compFactor l ht).mpr (t' _ pt qt)
  refine ⟨j,lift A,u,v,c,?_,eu,ev,ec⟩
  have hj := prepend k.endpoint x.val
  rw [hp.valid.endpt,hq.valid.endpt] at hj
  exact ⟨hj.left,hj.right,fun h k => hj.least h k⟩

noncomputable instance base : LiftedLetters.Base (Cut P d) where
  O := Lift
  idO := ident
  mul := comp
  steps := by
    intro x y f
    obtain ⟨p,h⟩ := At.someRep f
    exact leIff.mpr ⟨_,h.valid.endpt.symm⟩
  left := compLeft
  right := compRight
  assoc := compAssoc
  cancel := compCancel
  trivial := only
  join := compJoin

omit [Step H] [Data P H] [Original P H] in
theorem firstTail : (Cut.first P d).tail = d := by
  have e := (Cut.first P d).rest
  change 1*_ = d at e
  rwa [oneMul] at e

def reading (P : Type 1) [Data P H] [Original P H] (d : H) : Reading P d (Cut.first P d) where
  represents := At
  reflect := by
    intro a b f g p q hp hq h
    have k := (compFactor hp hq).mp h
    rwa [firstTail] at k

end LiftedIntervals
#print axioms LiftedIntervals.base
#print axioms LiftedIntervals.reading
