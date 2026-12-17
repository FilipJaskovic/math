import FJ.SetTheory.PartitionPrinciple.Forcing.Cofinality
import FJ.SetTheory.PartitionPrinciple.Diagrams.Construction.Inclusions

/-! Rational heights with a uniform margin for every strict comparison.
Only finite-precision maxima, never completeness of the real line, are
needed in the passage from heights to countable cofinality. -/
namespace DiagramStage
open LiftedProbe HorizontalProbe HorizontalWords
open Order (trans)
noncomputable section
namespace Heights

variable {X Y Z : Type 1} [Order X] [Order Y] [Order Z]

structure Weight where
  height : Rat
  cost : Rat
  pos : 0 < height
  small : height < 1
  charged : 0 < cost
  bounded : cost ≤ 1

def Covers (w : X → Weight) (x y : X) (b : Rat) :=
  ∀ u, u ≤ y → ¬u ≤ x → (w u).cost ≤ b

def Gap (w : X → Weight) (x y : X) :=
  ∃ b : Rat, 0 ≤ b ∧ (w x).height + b < (w y).height ∧ Covers w x y b

def Sound (w : X → Weight) :=
  ∀ {x y}, x ≤ y → ¬ y ≤ x → Gap w x y

def Lasts (e : EmbedOrder X Y) (w : X → Weight) (z : Y → Weight) :=
  (∀ x, z (e.run x) = w x) ∧
  ∀ {x y b}, x ≤ y → Covers w x y b → Covers z (e.run x) (e.run y) b

variable {w : X → Weight} {x y u : X}

theorem Gap.trans (a : Gap w x u) (b : Gap w u y) : Gap w x y := by
  obtain ⟨p,h,c,d⟩ := a
  obtain ⟨q,k,s,t⟩ := b
  refine ⟨max p q,by grind,by grind,?_⟩
  intro r l n
  by_cases m : r ≤ u
  · have h := d r m n
    grind
  have h := t r l m
  grind

theorem Lasts.chain {z : Y → Weight} {v : Z → Weight} {e : EmbedOrder X Y}
    {f : EmbedOrder Y Z} (a : Lasts e w z) (b : Lasts f z v) :
    Lasts (e.thenWith f) w v :=
  ⟨fun x => (b.1 _).trans (a.1 x), fun k t => b.2 (e.mono k) (a.2 k t)⟩

theorem Lasts.gap {z : Y → Weight} {e : EmbedOrder X Y} (a : Lasts e w z)
    (l : x ≤ y) (h : Gap w x y) : Gap z (e.run x) (e.run y) := by
  obtain ⟨p,k,t,c⟩ := h
  exact ⟨p,k,by rw [a.1,a.1]; exact t,a.2 l c⟩

theorem Sound.mono (a : Sound w) (e : x ≤ y) : (w x).height ≤ (w y).height := by
  by_cases b : y ≤ x
  · rw [Order.antisymm e b]; exact Rat.le_refl
  obtain ⟨_,h,k,_⟩ := a e b
  grind

theorem Sound.strict (a : Sound w) (e : x ≤ y) (u' : u ≤ y) (n : ¬u ≤ x) :
    (w x).height + (w u).cost < (w y).height := by
  obtain ⟨_,_,k,d⟩ := a e (fun h => n (trans u' h))
  have h := d u u' n
  grind

theorem enough {a : Rat} (h : 0 < a) : ∃ n : Nat, 1 < (n : Rat)*a := by
  let q := 1/a
  let n := (q.floor + 1).toNat
  have k := Rat.lt_floor_add_one q
  have e : q.floor + 1 ≤ (n : Int) := by unfold n; omega
  have f : (↑(q.floor + 1) : Rat) ≤ (n : Rat) := Rat.intCast_le_intCast.mpr e
  exact ⟨n,(Rat.div_lt_iff h).mp (by change q < _; grind)⟩


def mark (a : Weight) (n : Nat) := ((n : Rat)*a.height).floor.toNat

theorem atMost (a : Weight) (n : Nat) : mark a n ≤ n := by
  have k := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt a.small)
    (Rat.natCast_nonneg (a := n))
  rw [Rat.mul_one] at k
  have m := Rat.floor_monotone k
  have t : (n : Rat).floor = n := Rat.floor_intCast n
  unfold mark
  omega

theorem higher {a b : Weight} {c : Rat} {n : Nat}
    (k : 1 < (n : Rat)*c) (l : a.height + c ≤ b.height) : mark a n < mark b n := by
  have e := Rat.mul_le_mul_of_nonneg_left l (Rat.natCast_nonneg (a := n))
  rw [Rat.mul_add] at e
  have f := Rat.floor_le ((n : Rat)*a.height)
  have d : 0 ≤ ((n : Rat)*a.height).floor := Rat.le_floor_iff.mpr
    (Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt a.pos))
  have t : ((n : Rat)*a.height).floor + 1 ≤ ((n : Rat)*b.height).floor := by
    rw [Rat.le_floor_iff,Rat.intCast_add,Rat.intCast_one]
    grind
  unfold mark
  omega

def Sound.gauge (h : Sound w) : DiagramForcing.Gauge X where
  level x := mark (w x)
  bound x n := atMost _ _
  strict := by
    intro u
    obtain ⟨n,k⟩ := enough (w u).charged
    exact ⟨n,fun _ _ a b c => higher k (Rat.le_of_lt (h.strict a b c))⟩

/-- A nonempty set of heights admits approximations to its upper
boundary, without using real numbers. -/
theorem near {S : Type 1} [Nonempty S] (v : S → Weight) {d : Rat} (p : 0 < d) :
    ∃ a, ∀ b, (v b).height < (v a).height + d := by
  obtain ⟨n,l⟩ := enough (p)
  obtain ⟨a,h⟩ := DiagramForcing.boundedMax (fun i => mark (v i) n) n (fun i => atMost _ n)
  refine ⟨a,fun b => ?_⟩
  apply Classical.byContradiction
  intro k
  exact Nat.not_lt.mpr (h b) (higher l (Rat.not_lt.mp k))

/-- The gap allocated to one new letter with old prefix set P and
first exit z. The number c bounds every missed cost before the exit. -/
structure Band (w : X → Weight) (P : X → Prop) (z : X) where
  cap : Rat
  u : Rat
  d : Rat
  c : Rat
  enabled : 0 < d
  nonneg : 0 ≤ c
  starts : 0 < u
  charge : ∀ x, x ≤ z → ¬P x → (w x).cost ≤ c
  bound : ∀ x, P x → (w x).height ≤ cap
  room : cap + d < u
  last : u + d + c < (w z).height

theorem bands (h : Sound w) {P : X → Prop} {k z : X}
    (nonempty : ∃ x, P x) (upper : ∀ x, P x → x ≤ k)
    (down : ∀ {x y}, P y → x ≤ y → P x) (a : k ≤ z) (n : ¬z ≤ k) :
    Nonempty (Band w P z) := by
  obtain ⟨b,hb,e,m⟩ := h a n
  let d := ((w z).height - (w k).height - b)/5
  have hd : 0 < d := by unfold d; grind
  haveI : Nonempty {x // P x} := ⟨⟨_,nonempty.choose_spec⟩⟩
  obtain ⟨⟨x,hx⟩,t⟩ := near (fun y : {x // P x} => w y.val) hd
  have y := h.mono (upper x hx)
  have p := (w x).pos
  refine ⟨⟨(w x).height+d,(w x).height+3*d,d,max b ((w k).height-(w x).height),
    hd,by grind,by grind,?_,fun v g => Rat.le_of_lt (t ⟨v,g⟩),by grind,?_⟩⟩
  · intro v l r
    by_cases g : v ≤ k
    · have o := h.strict (upper x hx) g (fun k => r (down hx k))
      grind
    have o := m v l g
    grind
  unfold d
  grind

end Heights
end
end DiagramStage

#print axioms DiagramStage.Heights.Sound.gauge
#print axioms DiagramStage.Heights.bands
