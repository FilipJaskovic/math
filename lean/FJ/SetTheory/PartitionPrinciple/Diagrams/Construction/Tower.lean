import FJ.SetTheory.PartitionPrinciple.Diagrams.Construction.Limits

/-! The operations and laws at a limit stage. No countability or regularity
is needed to take the union of this directed system. -/
namespace DiagramStage
open LiftedProbe HorizontalProbe HorizontalWords
open Order (trans)
open DiagramStage.System (endpt root fits)
noncomputable section


structure Tower (I : Type 1) [Index I] where
  T : I → Type 1
  P : I → Type 1
  [lowOrd : ∀ i, Monoid (T i)]
  [joins : ∀ i, Joins (T i)]
  [highOrd : ∀ i, Order (P i)]
  [highMul : ∀ i, Mul (P i)]
  [sys : ∀ i, System (P i) (T i)]
  next : ∀ {i j}, i ≤ j → Pass (P i) (P j)
  sameLow : ∀ {i} (x : T i), (next Order.rfl).low.run x = x
  sameHigh : ∀ {i} (x : P i), (next Order.rfl).high.run x = x
  chainLow : ∀ {i j k} (a : i ≤ j) (b : j ≤ k) (x : T i),
    (next b).low.run ((next a).low.run x) = (next (trans a b)).low.run x
  chainHigh : ∀ {i j k} (a : i ≤ j) (b : j ≤ k) (x : P i),
    (next b).high.run ((next a).high.run x) = (next (trans a b)).high.run x

attribute [instance] Tower.lowOrd Tower.joins Tower.highOrd Tower.highMul Tower.sys

variable {I : Type 1} [Index I] {i j k : I}
namespace Tower
variable (D : Tower I)

abbrev bottom : Series I where
  X := D.T
  lift a := (D.next a).low
  unit := D.sameLow
  through := D.chainLow

abbrev top : Series I where
  X := D.P
  lift a := (D.next a).high
  unit := D.sameHigh
  through := D.chainHigh

abbrev H := D.bottom.Limit
abbrev A := D.top.Limit
abbrev into (i : I) : D.T i → D.H := D.bottom.inc i
abbrev put (i : I) : D.P i → D.A := D.top.inc i

instance unit : One D.H where one := D.into Index.first 1

theorem one (i : I) : D.into i 1 = 1 := by
  obtain ⟨j,p,q⟩ := Index.later i Index.first
  change D.bottom.inc i _ = D.bottom.inc _ _
  rw [← D.bottom.move p,← D.bottom.move q]
  exact congrArg (D.bottom.inc j) ((D.next p).unit.trans (D.next q).unit.symm)

def prod (i : I) (x y : D.bottom.X i) : D.bottom.X i :=
  (show D.T i from x) * (show D.T i from y)

instance mul : Mul D.H where mul := Series.binary D.prod

theorem prodInto (x y : D.T i) : D.into i x * D.into i y = D.into i (x*y) :=
  Series.applied D.prod (fun p x y => ((D.next p).mul x y).symm)


theorem cmp {x y : D.T i} : D.into i x ≤ D.into i y ↔ x ≤ y := D.bottom.order

theorem enter (x : D.H) : ∃ i, ∃ a : D.T i, x = D.into i a := D.bottom.represented x

theorem triple (x y z : D.H) :
    ∃ i, ∃ a b c : D.T i, x = D.into i a ∧ y = D.into i b ∧ z = D.into i c :=
  D.bottom.three x y z

instance structureH : Monoid D.H where
  oneMul := by
    intro x
    obtain ⟨i,a,rfl⟩ := D.enter x
    rw [← D.one i,D.prodInto,Monoid.oneMul]
  mulOne := by
    intro x
    obtain ⟨i,a,rfl⟩ := D.enter x
    rw [← D.one i,D.prodInto,Monoid.mulOne]
  assoc := by
    intro x y z
    obtain ⟨i,a,b,c,rfl,rfl,rfl⟩ := D.triple x y z
    rw [D.prodInto,D.prodInto,D.prodInto,D.prodInto,Monoid.assoc]
  leIff := by
    intro x y
    constructor
    · intro k
      obtain ⟨i,a,b,rfl,rfl⟩ := D.bottom.pair x y
      obtain ⟨z,rfl⟩ := Monoid.leIff.mp (D.cmp.mp k)
      exact ⟨D.into i z,(D.prodInto _ _).symm⟩
    rintro ⟨z,rfl⟩
    obtain ⟨i,a,b,rfl,rfl⟩ := D.bottom.pair x z
    exact (D.prodInto a b).symm ▸ D.cmp.mpr (append a b)
  cancel := by
    intro x y z k
    obtain ⟨i,a,b,c,rfl,rfl,rfl⟩ := D.triple x y z
    rw [D.prodInto,D.prodInto] at k
    exact congrArg (D.into i) (Monoid.cancel (D.bottom.inject k))

instance joinH : Joins D.H where
  inter := by
    rintro x y ⟨z,l,r⟩
    obtain ⟨i,a,b,c,rfl,rfl,rfl⟩ := D.triple x y z
    obtain ⟨w,h⟩ := Joins.inter ⟨_,D.cmp.mp l,D.cmp.mp r⟩
    exact ⟨_,(D.bottom.toLimit i).keep h⟩

def ends : D.A → D.H := Series.unary (F := D.top) (G := D.bottom) (fun _ => endpt)
def active : D.A → D.H := Series.unary (F := D.top) (G := D.bottom) (fun _ => root)

theorem endsPut (x : D.P i) : D.ends (D.put i x) = D.into i (endpt x) :=
  Series.eval _ (fun a => (D.next a).upper)
theorem activePut (x : D.P i) : D.active (D.put i x) = D.into i (root x) :=
  Series.eval _ (fun a => (D.next a).active)

def admissible (x y : D.A) := Composable D.ends D.active x y

theorem comp {x y : D.P i} : D.admissible (D.put i x) (D.put i y) ↔ fits x y := by
  unfold admissible Composable
  rw [D.endsPut,D.activePut,D.activePut,D.prodInto]
  exact D.cmp


/-- Total products away from composable pairs are immaterial. Normalize
them to their left input so the binary operation commutes with all maps. -/
def normalized (i : I) (x y : D.P i) : D.P i := by
  classical
  exact if fits x y then x*y else x

theorem natural (p : i ≤ j) (x y : D.P i) :
    D.normalized j ((D.next p).high.run x) ((D.next p).high.run y) =
      (D.next p).high.run (D.normalized i x y) := by
  unfold normalized
  by_cases k : fits x y
  · rw [if_pos k,if_pos ((D.next p).allowed.mpr k),(D.next p).prod k]
  rw [if_neg k,if_neg (fun h => k ((D.next p).allowed.mp h))]

instance multiplyA : Mul D.A where mul := Series.binary (F := D.top) D.normalized

theorem multiply {x y : D.P i} (h : fits x y) :
    D.put i x * D.put i y = D.put i (x*y) := by
  have k : D.put i x * D.put i y = D.put i (D.normalized i x y) :=
    Series.applied (F := D.top) D.normalized (@D.natural) (x := x) (y := y)
  exact k.trans (congrArg (D.put i) (if_pos h))

theorem order {x y : D.P i} : D.put i x ≤ D.put i y ↔ x ≤ y := D.top.order
theorem inject {x y : D.P i} : D.put i x = D.put i y ↔ x = y :=
  ⟨D.top.inject,congrArg _⟩
theorem faithful {x y : D.T i} : D.into i x = D.into i y ↔ x = y :=
  ⟨D.bottom.inject,congrArg _⟩

def first := D.put Index.first System.identity

theorem putId (i : I) : D.put i System.identity = D.first := by
  obtain ⟨j,p,q⟩ := Index.later i Index.first
  change D.top.inc i _ = D.top.inc _ _
  rw [← D.top.move p,← D.top.move q]
  exact congrArg (D.top.inc j) ((D.next p).first.trans (D.next q).first.symm)

theorem single (x : D.A) : ∃ i, ∃ a : D.P i, x = D.put i a := D.top.represented x
theorem pair (x y : D.A) :
    ∃ i, ∃ a b : D.P i, x = D.put i a ∧ y = D.put i b := D.top.pair x y
theorem three (x y z : D.A) :
    ∃ i, ∃ a b c : D.P i, x = D.put i a ∧ y = D.put i b ∧ z = D.put i c := D.top.three x y z


instance limitStage : System D.A D.H where
  endpt := D.ends
  root := D.active
  bound := by
    intro x
    obtain ⟨i,a,rfl⟩ := D.single x
    rw [D.endsPut,D.activePut]
    exact D.cmp.mpr (System.bound a)
  hor := by
    intro x y k
    obtain ⟨i,a,b,rfl,rfl⟩ := D.pair x y
    rw [D.endsPut,D.endsPut]
    exact D.cmp.mpr (System.hor (D.order.mp k))
  active := by
    intro x y k
    obtain ⟨i,a,b,rfl,rfl⟩ := D.pair x y
    rw [D.activePut,D.activePut]
    exact D.cmp.mpr (System.active (D.order.mp k))
  vertical := by
    intro x y z a b c d
    obtain ⟨i,p,q,r,rfl,rfl,rfl⟩ := D.three x y z
    rw [D.endsPut,D.endsPut] at c
    rw [D.activePut,D.activePut] at d
    exact D.order.mpr (System.vertical (D.order.mp a) (D.order.mp b)
      (D.faithful.mp c) (D.cmp.mp d))
  identity := D.first
  top := by rw [first,D.endsPut,System.top,D.one]
  base := by rw [first,D.activePut,System.base,D.one]
  initial := by
    intro x
    obtain ⟨i,a,rfl⟩ := D.single x
    rw [← D.putId i]
    exact D.order.mpr (System.initial a)
  unit := by
    intro x
    obtain ⟨i,a,rfl⟩ := D.single x
    have k : fits System.identity a := by
      unfold fits Composable
      rw [System.base]; exact initial _
    rw [← D.putId i,D.multiply k,System.unit]
  restrictTo := by
    intro x d k
    obtain ⟨i,a,b,rfl,rfl⟩ := D.top.common D.bottom x d
    rw [D.activePut] at k
    obtain ⟨r,u,v,t⟩ := System.restrictTo (D.cmp.mp k)
    exact ⟨D.put i r,D.order.mpr u,by rw [D.endsPut,D.endsPut,v],
      by rw [D.activePut,t]⟩
  mulEnd := by
    intro x y k
    obtain ⟨i,a,b,rfl,rfl⟩ := D.pair x y
    have h := D.comp.mp k
    rw [D.multiply h,D.endsPut,D.endsPut,D.endsPut,D.prodInto,System.mulEnd h]
  mulRoot := by
    intro x y k
    obtain ⟨i,a,b,rfl,rfl⟩ := D.pair x y
    have h := D.comp.mp k
    rw [D.multiply h,D.activePut,D.endsPut,D.activePut,D.prodInto,System.mulRoot h]
  extend := by
    intro x y k
    obtain ⟨i,a,b,rfl,rfl⟩ := D.pair x y
    have h := D.comp.mp k
    rw [D.multiply h]
    exact D.order.mpr (System.extend h)
  divide := by
    intro x y k
    obtain ⟨i,a,b,rfl,rfl⟩ := D.pair x y
    obtain ⟨c,h,rfl⟩ := System.divide (D.order.mp k)
    exact ⟨D.put i c,D.comp.mpr h,(D.multiply h).symm⟩
  order := by
    intro x y z l r
    obtain ⟨i,a,b,c,rfl,rfl,rfl⟩ := D.three x y z
    rw [D.multiply (D.comp.mp l), D.multiply (D.comp.mp r),D.order,D.order]
    exact System.order (D.comp.mp l) (D.comp.mp r)
  sameLeft := by
    intro x y z l k p q
    obtain ⟨i,a,b,c,rfl,rfl,rfl⟩ := D.three x y z
    rw [D.endsPut,D.endsPut] at k
    rw [D.multiply (D.comp.mp p),D.multiply (D.comp.mp q)]
    exact congrArg (D.put i) (System.sameLeft (D.order.mp l) (D.faithful.mp k)
      (D.comp.mp p) (D.comp.mp q))
  assoc := by
    intro x y z l k t
    obtain ⟨i,a,b,c,rfl,rfl,rfl⟩ := D.three x y z
    have h := D.comp.mp l
    have e := D.comp.mp k
    rw [D.multiply e] at t
    obtain ⟨s,f⟩ := System.assoc h e (D.comp.mp t)
    rw [D.multiply e,D.multiply h,D.multiply (D.comp.mp t),D.multiply s,f]
    exact ⟨D.comp.mpr s,rfl⟩
  joins := by
    rintro x y ⟨z,k,l⟩
    obtain ⟨i,a,b,c,rfl,rfl,rfl⟩ := D.three x y z
    obtain ⟨u,s,d⟩ := System.joins ⟨_,D.order.mp k,D.order.mp l⟩
    exact ⟨D.put i u,(D.top.toLimit _).keep s,
      by rw [D.endsPut,D.endsPut,D.endsPut]; exact (D.bottom.toLimit _).keep d⟩


def inclusion (i : I) : Pass (D.P i) D.A where
  low := D.bottom.toLimit i
  high := D.top.toLimit i
  unit := D.one _
  mul _ _ := (D.prodInto _ _).symm
  upper _ := D.endsPut _
  active _ := D.activePut _
  prod := fun k => (D.multiply k).symm

theorem lowMap (a : i ≤ j) (x : D.T i) :
    D.into j ((D.next a).low.run x) = D.into i x := D.bottom.move a x
theorem highMap (a : i ≤ j) (x : D.P i) :
    D.put j ((D.next a).high.run x) = D.put i x := D.top.move a x

end Tower
end
end DiagramStage

#print axioms DiagramStage.Tower.structureH
#print axioms DiagramStage.Tower.joinH
#print axioms DiagramStage.Tower.limitStage
#print axioms DiagramStage.Tower.inclusion
