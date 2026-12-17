import Std

/-!
The induction for common continuations in a lifted probe extension.
This file checks a conditional algebraic theorem. It does not implement
the horizontal monoid construction, word normalization or forcing.
-/
namespace LiftedProbe

class Order (A : Type 1) extends LE A where
  rfl : ∀ {a : A}, a ≤ a
  trans : ∀ {a b c : A}, a ≤ b → b ≤ c → a ≤ c
  antisymm : ∀ {a b : A}, a ≤ b → b ≤ a → a = b

variable {S : Type 1} [Order S]

structure Join (x y z : S) : Prop where
  left : x ≤ z
  right : y ≤ z
  least : ∀ {w}, x ≤ w → y ≤ w → z ≤ w

theorem Join.symm {x y z : S} (j : Join x y z) : Join y x z :=
  ⟨j.right, j.left, fun h k => j.least k h⟩

theorem Join.unique {x y z w : S} (j : Join x y z) (k : Join x y w) : z = w :=
  Order.antisymm (j.least k.left k.right) (k.least j.left j.right)

abbrev Compatible (x y : S) := ∃ z, x ≤ z ∧ y ≤ z

class Horizontal (H : Type 1) extends Order H, Mul H where
  old : H → Prop
  right : ∀ {x y : H}, x ≤ y → ∃ z, y = x * z
  mulExt : ∀ (x y : H), x ≤ x*y
  prefLe : ∀ (x : H) {y z : H}, x * y ≤ x * z ↔ y ≤ z
  join : ∀ {x y : H}, Compatible x y → ∃ z, Join x y z
  oldJoin : ∀ {x y z : H}, Join x y z → old x → old y → old z

open Horizontal (old)
open Order (trans)

theorem leOfEq {a b : S} (e : a = b) : a ≤ b := e ▸ Order.rfl

variable {H : Type 1} [Horizontal H]

theorem prefixJoin {x y z : H} (j : Join x y z) (a : H) :
    Join (a*x) (a*y) (a*z) := by
  refine ⟨(Horizontal.prefLe a).mpr j.left, (Horizontal.prefLe a).mpr j.right, ?_⟩
  intro w xw yw
  obtain ⟨k, rfl⟩ := Horizontal.right (trans (Horizontal.mulExt a x) xw)
  · exact (Horizontal.prefLe a).mpr <| j.least
      ((Horizontal.prefLe a).mp xw) ((Horizontal.prefLe a).mp yw)

class Data (P : Type 1) (H : outParam (Type 1)) [Horizontal H] extends Order P, Mul P where
  hor : P → H
  act : P → H
  size : P → Nat
  letter : P → Prop

open Data

variable {P : Type 1} [Data P H]

def Fits (p u : P) : Prop := act p ≤ hor p * act u

structure Restricts (p q : P) (d : H) : Prop where
  below : p ≤ q
  same : hor q = hor p
  root : act q = d
  bound : size q ≤ size p

structure Begins (f p u : P) : Prop where
  kind : letter p
  fits : Fits p u
  prod : f = p * u
  same : act p = act f
  shorter : size u < size f

def Front (f p : P) : Prop :=
  (size f = 0 ∧ p = f) ∨ ∃ u, Begins f p u

structure Result (f g j : P) : Prop where
  diagram : Join f g j
  horizontal : Join (hor f) (hor g) (hor j)
  root : old (act f) → old (act g) → old (act j)
  bound : size f = 0 ∨ size g = 0 → size j ≤ size f + size g

/-- Every common continuation starting in another direction has to
cross this boundary. In the word construction b is the prescribed old
lift restricted to the current interval, and p*b is its old coefficient. -/
structure Exit (p b : P) : Prop where
  fits : Fits p b
  same : act (p*b) = act p
  oldTail : size b = 0
  oldProd : size (p*b) = 0
  cross : ∀ {g t r : P}, Front g t → ¬hor t ≤ hor p → p ≤ r → g ≤ r → p*b ≤ r
  horizontal : ∀ {g t : P} {x : H}, Front g t → ¬hor t ≤ hor p →
    hor p ≤ x → hor g ≤ x → hor (p*b) ≤ x

/-- Local hypotheses used in the induction. A product with incompatible
active roots can have an arbitrary default value, since all statements
about products use Fits. -/
class Algebra (P : Type 1) (H : outParam (Type 1)) [Horizontal H] [Data P H] : Prop where
  range : ∀ (f : P), hor f ≤ act f
  horiz : ∀ {x y : P}, x ≤ y → hor x ≤ hor y
  active : ∀ {x y : P}, x ≤ y → act x ≤ act y
  vertical : ∀ {x y z : P}, x ≤ y → x ≤ z → hor y = hor x → act y ≤ act z → y ≤ z
  restrictTo : ∀ {x : P} {d : H}, act x ≤ d → ∃ u, Restricts x u d
  mulHor : ∀ {p u : P}, Fits p u → hor (p*u) = hor p * hor u
  mulAct : ∀ {p u : P}, Fits p u → act (p*u) = hor p * act u
  extendsLeft : ∀ {p u : P}, Fits p u → p ≤ p*u
  factor : ∀ {p r : P}, p ≤ r → ∃ u, Fits p u ∧ r = p*u
  mulOrder : ∀ {p u v : P}, Fits p u → Fits p v → (p*u ≤ p*v ↔ u ≤ v)
  sameLeft : ∀ {p q x : P}, p ≤ q → hor q = hor p → Fits p x → Fits q x → p*x = q*x
  lenOld : ∀ {p u : P}, Fits p u → size p = 0 → size (p*u) = size u
  assocFit : ∀ {p b u : P}, Fits p b → Fits b u → Fits p (b*u) →
    Fits (p*b) u ∧ (p*b)*u = p*(b*u)
  split : ∀ {f : P}, size f ≠ 0 → ∃ p u, Begins f p u
  zeroHor : ∀ {f : P}, size f = 0 → old (hor f)
  letterFresh : ∀ {p : P}, letter p → ¬ old (hor p)
  intervalOld : ∀ {p u : P}, letter p → old (act p) → Fits p u →
    (old (act (p*u)) ↔ old (act u))

class Rules (P : Type 1) (H : outParam (Type 1)) [Horizontal H] [Data P H] extends Algebra P H where
  oldCase : ∀ {f g : P}, act f = act g → size f = 0 → size g = 0 →
    Compatible f g → ∃ j, Result f g j
  letterCase : ∀ {p q : P}, act p = act q → letter p → letter q → hor p = hor q →
    Compatible p q → ∃ j, Result p q j
  prefixCase : ∀ {y p : P}, act y = act p → size y = 0 → letter p → hor y ≤ hor p →
    Compatible y p → ∃ j, Result y p j
  closed : ∀ {p : P}, letter p → old (act p) → ∃ b, Exit p b
  boundary : ∀ {p g t : P}, letter p → Front g t → act p = act g → ¬ hor t ≤ hor p →
    ∃ b, Exit p b

section Basic
variable [Algebra P H]
open Algebra

theorem fitUp {p u v : P} (fu : Fits p u) (h : u ≤ v) : Fits p v :=
  trans fu ((Horizontal.prefLe _).mpr (active h))

theorem fitAt {p u : P} {d : H} (f : Fits p u) (e : act (p*u) = d) :
    act p ≤ d := by
  rw [← e, mulAct f]
  exact f

theorem takeRest {p q x : P} {d : H} (r : Restricts p q d)
    (px : p ≤ x) (h : d ≤ act x) : q ≤ x :=
  vertical r.below px r.same (r.root ▸ h)

theorem Begins.le {f p u : P} (g : Begins f p u) : p ≤ f :=
  g.prod ▸ extendsLeft g.fits

omit [Algebra P H] in
theorem Begins.front {f p u : P} (g : Begins f p u) : Front f p :=
  Or.inr ⟨u, g⟩

omit [Algebra P H] in
theorem Result.symm {f g j : P} (u : Result f g j) : Result g f j := by
  refine ⟨u.diagram.symm, u.horizontal.symm, fun a b => u.root b a, ?_⟩
  intro k
  rw [Nat.add_comm]
  exact u.bound k.symm

theorem Join.lowerOfLe {x y z : S} (j : Join x y z) (h : x ≤ y) : z = y :=
  Order.antisymm (j.least h Order.rfl) j.right

theorem carryJoin {p u v j : P} (fu : Fits p u) (fv : Fits p v) (h : Join u v j) :
    Join (p*u) (p*v) (p*j) := by
  have fj := fitUp fu h.left
  refine ⟨(mulOrder fu fj).mpr h.left, (mulOrder fv fj).mpr h.right, ?_⟩
  intro x a b
  obtain ⟨w, fw, rfl⟩ := factor (trans (extendsLeft fu) a)
  exact (mulOrder fj fw).mpr <| h.least ((mulOrder fu fw).mp a) ((mulOrder fv fw).mp b)

theorem carryHor {p u v j : P} (fu : Fits p u) (fv : Fits p v) (fj : Fits p j)
    (h : Join (hor u) (hor v) (hor j)) :
    Join (hor (p*u)) (hor (p*v)) (hor (p*j)) := by
  rw [mulHor fu, mulHor fv, mulHor fj]
  exact prefixJoin h _

end Basic

variable [Rules P H]
open Algebra Rules

def Below (P : Type 1) [Data P H] (n : Nat) : Prop :=
  ∀ {f g : P}, size f + size g < n → Compatible f g → ∃ j, Result f g j

/-- Intersect a path with the boundary of its first letter. -/
theorem throughExit {f p u b : P} {n : Nat}
    (ih : Below (H := H) P n) (small : size f ≤ n)
    (s : Begins f p u) (e : Exit p b) (k : Compatible f (p*b)) :
    ∃ j, Result f (p*b) j ∧ size j < size f := by
  obtain ⟨r, fr, br⟩ := k
  obtain ⟨w, fw, hw⟩ := factor (trans s.le fr)
  rw [s.prod, hw] at fr
  rw [hw] at br
  have uw := (mulOrder s.fits fw).mp fr
  have bw := (mulOrder e.fits fw).mp br
  have ub : size u + size b < n := by
    rw [e.oldTail, Nat.add_zero]
    exact Nat.lt_of_lt_of_le s.shorter small
  obtain ⟨d, h⟩ := ih ub ⟨w, uw, bw⟩
  have fd := fitUp s.fits h.diagram.left
  have jd := carryJoin s.fits e.fits h.diagram
  have jh := carryHor s.fits e.fits fd h.horizontal
  rw [← s.prod] at jd jh
  obtain ⟨z, fz, dz⟩ := factor h.diagram.right
  have eq : size (p*d) = size d := by
    rw [dz] at fd ⊢
    obtain ⟨fbz, pe⟩ := assocFit e.fits fz fd
    rw [← pe, lenOld fbz e.oldProd, lenOld fz e.oldTail]
  have hd := h.bound (Or.inr e.oldTail)
  rw [e.oldTail, Nat.add_zero] at hd
  have lt : size (p*d) < size f := eq ▸ (Nat.lt_of_le_of_lt hd s.shorter)
  refine ⟨p*d, ⟨jd, jh, ?_, fun _ => Nat.le_trans (Nat.le_of_lt lt) (Nat.le_add_right _ _)⟩, lt⟩
  intro of' ob
  have op : old (act p) := s.same ▸ of'
  apply (intervalOld s.kind op fd).mpr
  apply h.root
  · apply (intervalOld s.kind op s.fits).mp
    rwa [← s.prod]
  · exact (intervalOld s.kind op e.fits).mp ob

/-- Choose a boundary with a first position forced by the other path. -/
theorem different {f p u g t : P} {n : Nat} (ih : Below (H := H) P n)
    (sz : size f + size g ≤ n) (same : act f = act g) (s : Begins f p u)
    (k : Front g t) (dir : ¬hor t ≤ hor p) (fg : Compatible f g) :
    ∃ j, Result f g j := by
  obtain ⟨b, e⟩ := boundary s.kind k (s.same.trans same) dir
  obtain ⟨r, fr, gr⟩ := fg
  have br := e.cross k dir (trans s.le fr) gr
  have sn : size f ≤ n := Nat.le_trans (Nat.le_add_right _ _) sz
  obtain ⟨y, fy, lt⟩ := throughExit ih sn s e ⟨r,fr,br⟩
  have yn := Nat.lt_of_lt_of_le (Nat.add_lt_add_right lt (size g)) sz
  obtain ⟨j, jy⟩ := ih yn ⟨r, fy.diagram.least fr br, gr⟩
  refine ⟨j, ⟨⟨trans fy.diagram.left jy.diagram.left, jy.diagram.right, ?_⟩,
    ⟨trans fy.horizontal.left jy.horizontal.left, jy.horizontal.right, ?_⟩, ?_, ?_⟩⟩
  · intro z fz gz
    exact jy.diagram.least (fy.diagram.least fz <| e.cross k dir (trans s.le fz) gz) gz
  · intro z fz gz
    exact jy.horizontal.least (fy.horizontal.least fz <|
      e.horizontal k dir (trans (horiz s.le) fz) gz) gz
  · intro of' og
    apply jy.root _ og
    exact fy.root of' (by rwa [e.same, s.same])
  · intro zero
    have pos := s.shorter
    have zg : size g = 0 := by omega
    exact Nat.le_trans (jy.bound (Or.inr zg)) (Nat.add_le_add_right (Nat.le_of_lt lt) _)


/-- Restrict both a head and its suffix to the first common root. -/
theorem alignSuffix {f p u q : P} (s : Begins f p u) (pq : p ≤ q) (hp : hor q = hor p) :
    ∃ v, Fits q v ∧ Restricts f (q*v) (act q) ∧ size v < size f := by
  have le : hor p * act u ≤ act q := by
    rw [← mulAct s.fits, ← s.prod, ← s.same]
    exact active pq
  obtain ⟨x, hx⟩ := Horizontal.right (trans (Horizontal.mulExt _ _) le)
  rw [hx] at le
  obtain ⟨v, r⟩ := restrictTo ((Horizontal.prefLe _).mp le : act u ≤ x)
  have pv := fitUp s.fits r.below
  have qv : Fits q v := by
    unfold Fits
    rw [hx, hp, r.root]
    exact Order.rfl
  have root : act (q*v) = act q := by rw [mulAct qv, hp, r.root, hx]
  have ext : f ≤ q*v := by
    rw [← sameLeft pq hp pv qv, s.prod]
    exact (mulOrder s.fits pv).mpr r.below
  have horEq : hor (q*v) = hor f := by rw [mulHor qv, hp, r.same, s.prod, mulHor s.fits]
  obtain ⟨y, ry⟩ := restrictTo (trans (active ext) (leOfEq root))
  have eq := Order.antisymm (takeRest ry ext (leOfEq root.symm))
    (vertical ext ry.below horEq (leOfEq (root.trans ry.root.symm)))
  rw [eq] at ry
  exact ⟨v, qv, ry, Nat.lt_of_le_of_lt r.bound s.shorter⟩

theorem aligned {f g p q u v : P} {n : Nat} (ih : Below (H := H) P n)
    (sz : size f + size g ≤ n) (same : act f = act g)
    (s : Begins f p u) (t : Begins g q v) (hp : hor p = hor q)
    (fg : Compatible f g) : ∃ j, Result f g j := by
  obtain ⟨r, fr, gr⟩ := fg
  have pp : act p = act q := s.same.trans (same.trans t.same.symm)
  obtain ⟨k, hk⟩ := letterCase pp s.kind t.kind hp ⟨r, trans s.le fr, trans t.le gr⟩
  have hq := hk.horizontal.lowerOfLe (leOfEq hp)
  have kp := hq.trans hp.symm
  obtain ⟨x, kx, fx, xn⟩ := alignSuffix s hk.diagram.left kp
  obtain ⟨y, ky, gy, yn⟩ := alignSuffix t hk.diagram.right hq
  have kr := hk.diagram.least (trans s.le fr) (trans t.le gr)
  have xr := takeRest fx fr (active kr)
  have yr := takeRest gy gr (active kr)
  obtain ⟨w, kw, rw'⟩ := factor kr
  rw [rw'] at xr yr
  have bound := Nat.lt_of_lt_of_le (Nat.add_lt_add xn yn) sz
  obtain ⟨j, hj⟩ := ih bound ⟨w, (mulOrder kx kw).mp xr, (mulOrder ky kw).mp yr⟩
  have kj := fitUp kx hj.diagram.left
  have jd := carryJoin kx ky hj.diagram
  have jh := carryHor kx ky kj hj.horizontal
  rw [fx.same, gy.same] at jh
  refine ⟨k*j, ⟨⟨trans fx.below jd.left, trans gy.below jd.right, ?_⟩, jh, ?_, ?_⟩⟩
  · intro z fz gz
    have kz := hk.diagram.least (trans s.le fz) (trans t.le gz)
    exact jd.least (takeRest fx fz (active kz)) (takeRest gy gz (active kz))
  · intro of' og
    have op : old (act p) := s.same ▸ of'
    have oq : old (act q) := t.same ▸ og
    have ok := hk.root op oq
    have xp : Fits p x := by
      unfold Fits at kx ⊢
      rw [kp] at kx
      exact trans (active hk.diagram.left) kx
    have yp : Fits p y := by
      unfold Fits at ky ⊢
      rw [kp] at ky
      exact trans (active hk.diagram.left) ky
    rw [← sameLeft hk.diagram.left kp (fitUp xp hj.diagram.left) kj]
    apply (intervalOld s.kind op (fitUp xp hj.diagram.left)).mpr
    apply hj.root
    · apply (intervalOld s.kind op xp).mp
      rwa [sameLeft hk.diagram.left kp xp kx, fx.root]
    · apply (intervalOld s.kind op yp).mp
      rwa [sameLeft hk.diagram.left kp yp ky, gy.root]
  · intro z
    omega


theorem oldAndPath {f g p u : P} {n : Nat} (ih : Below (H := H) P n)
    (sz : size f + size g ≤ n) (same : act f = act g) (sm : size f = 0)
    (s : Begins g p u) (fg : Compatible f g) : ∃ j, Result f g j := by
  by_cases hp : hor f ≤ hor p
  · obtain ⟨r, fr, gr⟩ := fg
    obtain ⟨k, hk⟩ := prefixCase (same.trans s.same.symm) sm s.kind hp
      ⟨r, fr, trans s.le gr⟩
    have kp := hk.horizontal.lowerOfLe hp
    have pg : act g ≤ act k := trans (leOfEq s.same.symm) (active hk.diagram.right)
    obtain ⟨z, gz⟩ := restrictTo pg
    have kz := vertical hk.diagram.right (trans s.le gz.below) kp (leOfEq gz.root.symm)
    refine ⟨z, ⟨⟨trans hk.diagram.left kz, gz.below, ?_⟩, ?_, ?_, ?_⟩⟩
    · intro w fw gw
      exact takeRest gz gw (active <| hk.diagram.least fw (trans s.le gw))
    · rw [gz.same]
      exact ⟨trans hp (horiz s.le), Order.rfl, fun _ gw => gw⟩
    · intro of' og
      rw [gz.root]
      exact hk.root of' (s.same ▸ og)
    · exact fun _ => Nat.le_trans gz.bound (Nat.le_add_left _ _)
  · rw [Nat.add_comm] at sz
    obtain ⟨j, hj⟩ := different ih sz same.symm s (Or.inl ⟨sm, rfl⟩) hp
      (let ⟨r, fr, gr⟩ := fg; ⟨r, gr, fr⟩)
    exact ⟨j, hj.symm⟩

theorem commonRoot {f g : P} {n : Nat} (ih : Below (H := H) P n)
    (sz : size f + size g ≤ n) (same : act f = act g) (fg : Compatible f g) :
    ∃ j, Result f g j := by
  have gf : Compatible g f := let ⟨r, fr, gr⟩ := fg; ⟨r, gr, fr⟩
  by_cases sf : size f = 0
  · by_cases sg : size g = 0
    · exact oldCase same sf sg fg
    obtain ⟨q, v, t⟩ := split sg
    exact oldAndPath ih sz same sf t fg
  obtain ⟨p, u, s⟩ := split sf
  by_cases sg : size g = 0
  · rw [Nat.add_comm] at sz
    obtain ⟨j, hj⟩ := oldAndPath ih sz same.symm sg s gf
    exact ⟨j, hj.symm⟩
  obtain ⟨q, v, t⟩ := split sg
  by_cases hp : hor p ≤ hor q
  · by_cases hq : hor q ≤ hor p
    · exact aligned ih sz same s t (Order.antisymm hp hq) fg
    exact different ih sz same s t.front hq fg
  rw [Nat.add_comm] at sz
  obtain ⟨j, hj⟩ := different ih sz same.symm t s.front hp gf
  exact ⟨j, hj.symm⟩

theorem bySize (n : Nat) (ih : Below (H := H) P n) {f g : P}
    (sz : size f + size g ≤ n) (fg : Compatible f g) : ∃ j, Result f g j := by
  obtain ⟨r, fr, gr⟩ := fg
  obtain ⟨d, hd⟩ := Horizontal.join (x := act f) (y := act g) ⟨act r, active fr, active gr⟩
  obtain ⟨x, fx⟩ := restrictTo hd.left
  obtain ⟨y, gy⟩ := restrictTo hd.right
  have dn := Nat.le_trans (Nat.add_le_add fx.bound gy.bound) sz
  have dr := hd.least (active fr) (active gr)
  obtain ⟨j, hj⟩ := commonRoot ih dn (fx.root.trans gy.root.symm)
    ⟨r, takeRest fx fr dr, takeRest gy gr dr⟩
  refine ⟨j, ⟨⟨trans fx.below hj.diagram.left, trans gy.below hj.diagram.right, ?_⟩,
    ?_, ?_, ?_⟩⟩
  · intro w fw gw
    have dw := hd.least (active fw) (active gw)
    exact hj.diagram.least (takeRest fx fw dw) (takeRest gy gw dw)
  · rw [← fx.same, ← gy.same]
    exact hj.horizontal
  · intro of' og
    have od := Horizontal.oldJoin hd of' og
    exact hj.root (fx.root ▸ od) (gy.root ▸ od)
  · intro z
    have le := Nat.add_le_add fx.bound gy.bound
    have zero : size x = 0 ∨ size y = 0 := by
      have := fx.bound
      have := gy.bound
      omega
    exact Nat.le_trans (hj.bound zero) le

theorem allSizes (n : Nat) : Below (H := H) P n := by
  induction n with
  | zero => intro f g lt; omega
  | succ n ih =>
    intro f g lt
    exact bySize n ih (Nat.le_of_lt_succ lt)

theorem continuation {f g : P} (fg : Compatible f g) : ∃ j, Result f g j :=
  allSizes _ (Nat.lt_succ_self (size f + size g)) fg


/-- A gate divides every extension with an old lift at any root. The last
field also applies to the newly inserted probe before its boundary. -/
structure Gate (f a g : P) : Prop where
  above : f ≤ g
  under : g ≤ a
  root : old (act g)
  oldLift : size g = 0
  oldPath : ∀ {y}, f ≤ y → size y = 0 → g ≤ y
  newPath : ∀ {y t}, f ≤ y → Front y t → ¬hor t ≤ hor a → g ≤ y

theorem crossToOld {p y b : P} (k : letter p) (e : Exit p b)
    (le : p ≤ y) (zero : size y = 0) : p*b ≤ y := by
  apply e.cross (Or.inl ⟨zero, rfl⟩) _ le Order.rfl
  intro hp
  have eq := Order.antisymm hp (horiz le)
  exact letterFresh k (eq ▸ zeroHor zero)

theorem oldGateBounded {a : P} (sa : size a = 0) (n : Nat) {f : P}
    (lim : size f < n) (root : old (act f)) (fa : f ≤ a) :
    ∃ g, Gate f a g := by
  induction n generalizing f with
  | zero => omega
  | succ n ih =>
    by_cases z : size f = 0
    · exact ⟨f, ⟨Order.rfl, fa, root, z, fun h _ => h, fun h _ _ => h⟩⟩
    obtain ⟨p, u, s⟩ := split z
    have op : old (act p) := s.same ▸ root
    obtain ⟨b, e⟩ := closed s.kind op
    have ca := crossToOld s.kind e (trans s.le fa) sa
    obtain ⟨j, hj, len⟩ := throughExit (allSizes (size f)) (Nat.le_refl _) s e
      ⟨a, fa, ca⟩
    have oj := hj.root root (e.same ▸ op)
    obtain ⟨g, hg⟩ := ih (show size j < n by omega) oj (hj.diagram.least fa ca)
    refine ⟨g, ⟨trans hj.diagram.left hg.above, hg.under, hg.root, hg.oldLift, ?_, ?_⟩⟩
    · intro y fy sy
      apply hg.oldPath _ sy
      exact hj.diagram.least fy (crossToOld s.kind e (trans s.le fy) sy)
    · intro y t fy fr ht
      apply hg.newPath _ fr ht
      have h : ¬ hor t ≤ hor p := fun tp => ht (trans tp (horiz (trans s.le fa)))
      exact hj.diagram.least fy (e.cross fr h (trans s.le fy) Order.rfl)

theorem oldGate {a f : P} (sa : size a = 0) (root : old (act f)) (fa : f ≤ a) :
    ∃ g, Gate f a g :=
  oldGateBounded sa _ (Nat.lt_succ_self _) root fa


/-- The argument covers both the insertion step and subsequent steps.
The earlier position need only divide a restriction of the probe. -/
structure Profile (a m : P) (path : Nat → P) (stop : H) : Prop where
  anchor : size a = 0
  full : act a = hor a
  marker : act m = hor m
  chain : ∀ i, path i ≤ a
  before : ∀ i, act (path i) ≤ hor m
  oldRanks : ∀ i, old (act (path i))
  horizontal : ∀ {x d : H}, x ≤ hor a → x ≤ d → hor m ≤ d → d ≤ stop → d ≠ stop →
    ∃ i, x ≤ act (path i)
  form : ∀ {v : P} {d : H}, Restricts m v d → d ≤ stop → d ≠ stop →
    size v = 0 ∨ ∃ t, Front v t ∧ ¬hor t ≤ hor a
  previous : ∀ {g v : P}, g ≤ a → old (act g) → size g = 0 → g ≤ v → m ≤ v →
    act v ≤ stop → act v ≠ stop → ∃ i, g ≤ path i

theorem persistence {a m : P} {path : Nat → P} {stop : H}
    (c : Profile a m path stop) {f v : P} (fa : f ≤ a) (fv : f ≤ v)
    (mv : m ≤ v) (endLe : act v ≤ stop) (early : act v ≠ stop) :
    ∃ i, f ≤ path i := by
  have ha : act f ≤ hor a := trans (active fa) (leOfEq c.full)
  have hm : hor m ≤ act v := trans (leOfEq c.marker.symm) (active mv)
  obtain ⟨i, hi⟩ := c.horizontal ha (active fv) hm endLe early
  obtain ⟨u, hu⟩ := restrictTo hi
  have ua := takeRest hu fa (active <| c.chain i)
  obtain ⟨g, hg⟩ := oldGate c.anchor (hu.root ▸ c.oldRanks i) ua
  obtain ⟨j, hj⟩ := continuation (f := f) (g := m) ⟨v, fv, mv⟩
  have fj : hor f ≤ hor m := by
    have hfr : hor f ≤ act f := Algebra.range f
    have le : act (path i) ≤ hor m := c.before i
    exact trans hfr (trans hi le)
  obtain ⟨w, mw⟩ := restrictTo (active mv)
  have jw := vertical hj.diagram.right mw.below (hj.horizontal.lowerOfLe fj)
    (trans (active <| hj.diagram.least fv mv) (leOfEq mw.root.symm))
  have uw := takeRest hu (trans hj.diagram.left jw) (by
    rw [mw.root]
    exact trans (c.before i) hm)
  have gw : g ≤ w := by
    rcases c.form mw endLe early with z | ⟨t, fr, ht⟩
    · exact hg.oldPath uw z
    · exact hg.newPath uw fr ht
  obtain ⟨k, gk⟩ := c.previous hg.under hg.root hg.oldLift gw mw.below
    (by rwa [mw.root]) (by rwa [mw.root])
  exact ⟨k, trans hu.below (trans hg.above gk)⟩


/-- At the full common anchor every omitted divisor meets the new
probe for the first time. -/
theorem exactProfile {a m k : P} {path : Nat → P}
    (c : Profile a m path (act k)) (ak : a ≤ k) (mk : m ≤ k)
    {f : P} (fa : f ≤ a) (outside : ∀ i, ¬f ≤ path i) :
    ∃ j, Result f m j ∧ act j = act k := by
  obtain ⟨j, r⟩ := continuation ⟨k, trans fa ak, mk⟩
  refine ⟨j, r, ?_⟩
  apply Classical.byContradiction
  intro e
  obtain ⟨i, h⟩ := persistence c fa r.diagram.left r.diagram.right
    (active (r.diagram.least (trans fa ak) mk)) e
  exact outside i h

end LiftedProbe

#print axioms LiftedProbe.continuation
#print axioms LiftedProbe.oldGate
#print axioms LiftedProbe.exactProfile
