import FJ.Lattices.LongShadows.TransferQuaternion
import FJ.Lattices.LongShadows.Modular

/-!
# Tensor powers of the quaternion map

A mixer preserves the two lattices, is onto modulo the original one,
and multiplies the discriminant pairing by a prescribed sign. Tensoring
with another quaternion changes the sign and doubles the lower bound on
the product of the input and output support sizes.
-/

namespace FJ.Lattices.LongShadows.Transfer

open Rows

variable {n k m s : Nat} {L : IntLattice n} {a b c d e : Int}

/-- A lift of a similarity of the discriminant pairing. -/
structure Mixer (L : IntLattice n) (d : Int) (f : Rows k n → Rows k n) : Prop where
  additive : ∀ x y, f (add x y) = add (f x) (f y)
  base : ∀ {x}, Base x → Base (f x)
  dual : ∀ {x}, Dual L x → Dual L (f x)
  pair : ∀ {x y}, Dual L x → Dual L y → Integral (dot L (f x) (f y) - d * dot L x y)
  onto : ∀ y, Dual L y → ∃ x, Dual L x ∧ Base (sub y (f x))

variable {f g : Rows k n → Rows k n}

theorem Mixer.map_sub (hf : Mixer L d f) (x y : Rows k n) :
    f (sub x y) = sub (f x) (f y) := by
  have eq : add (sub x y) y = x := by
    funext i j; simp only [add, sub, addRat, subRat]; grind
  have h := hf.additive (sub x y) y
  rw [eq] at h
  funext i j
  have e := congrFun (congrFun h i) j
  simp only [add, addRat, sub, subRat] at e ⊢
  grind

theorem Mixer.comp (hf : Mixer L d f) (hg : Mixer L e g) :
    Mixer L (e*d) (fun x => f (g x)) := by
  refine ⟨fun x y => ?_, fun {_} hx => hf.base (hg.base hx),
    fun {_} hx => hf.dual (hg.dual hx), ?_, ?_⟩
  · rw [hg.additive, hf.additive]
  · intro x y hx hy
    have h := (hf.pair (hg.dual hx) (hg.dual hy)).add ((hg.pair hx hy).mul d)
    have eq : dot L (f (g x)) (f (g y)) - d * dot L (g x) (g y) +
          d * (dot L (g x) (g y) - e * dot L x y) =
        dot L (f (g x)) (f (g y)) - (↑(e*d) : Rat) * dot L x y := by
      rw [Rat.intCast_mul]; grind
    exact eq ▸ h
  · intro y hy
    obtain ⟨z, hz, h₁⟩ := hf.onto y hy
    obtain ⟨x, hx, h₂⟩ := hg.onto z hz
    refine ⟨x, hx, ?_⟩
    have h := h₁.add (hf.base h₂)
    rw [hf.map_sub] at h
    have eq : add (sub y (f z)) (sub (f z) (f (g x))) = sub y (f (g x)) := by
      funext i j; simp only [add, sub, addRat, subRat]; grind
    exact eq ▸ h

theorem quat_mixer (hm : Exponent L m) (hp : Parameters m a b c) (k : Nat) :
    Mixer L (-1) (quat (k := k) a b c) := by
  refine ⟨quat_add a b c, quat_base a b c, quat_dual a b c, ?_, ?_⟩
  · intro x y hx hy
    have hb : Base (scale (↑(factor a b c + 1) : Rat) y) :=
      fun i => hm.multiple hp.minus (hy i)
    have h := dot_base hx hb
    rw [dot_scale_right, Rat.intCast_add, Rat.intCast_one] at h
    rw [quat_dot, Rat.intCast_neg, Rat.intCast_one]
    have eq : (factor a b c : Rat) * dot L x y - -1 * dot L x y =
        ((factor a b c : Rat) + 1) * dot L x y := by grind
    rw [eq]
    exact h
  · intro y hy
    refine ⟨quat (-a) (-b) (-c) (neg y), quat_dual _ _ _ hy.neg, ?_⟩
    rw [quat_conjugate_right]
    have eq : sub y (scale (factor a b c) (neg y)) = scale (↑(factor a b c + 1) : Rat) y := by
      funext i j; simp only [sub, scale, neg, subRat, smulRat, negRat,
        Rat.intCast_add, Rat.intCast_one]; grind
    rw [eq]
    exact fun i => hm.multiple hp.minus (hy i)

/-- Apply the previous tensor power independently on all four blocks. -/
def eachBlock (f : Rows k n → Rows k n) (p : Rows (four k) n) : Rows (four k) n :=
  quad (f (left (left p))) (f (right (left p))) (f (left (right p))) (f (right (right p)))

theorem eachBlock_quad (f : Rows k n → Rows k n) (x y z w : Rows k n) :
    eachBlock f (quad x y z w) = quad (f x) (f y) (f z) (f w) := by
  simp only [eachBlock, quad, left_join, right_join]

theorem Mixer.blocks (hf : Mixer L d f) : Mixer L d (eachBlock f) := by
  constructor
  · intro p q
    obtain ⟨x, y, z, w, rfl⟩ := split_quad p
    obtain ⟨u, v, r, s, rfl⟩ := split_quad q
    simp only [eachBlock_quad, add_quad, hf.additive]
  · intro p hp
    obtain ⟨x, y, z, w, rfl⟩ := split_quad p
    obtain ⟨hx, hy, hz, hw⟩ := base_quad.mp hp
    rw [eachBlock_quad, base_quad]
    exact ⟨hf.base hx, hf.base hy, hf.base hz, hf.base hw⟩
  · intro p hp
    obtain ⟨x, y, z, w, rfl⟩ := split_quad p
    obtain ⟨hx, hy, hz, hw⟩ := dual_quad.mp hp
    rw [eachBlock_quad, dual_quad]
    exact ⟨hf.dual hx, hf.dual hy, hf.dual hz, hf.dual hw⟩
  · intro p q hp hq
    obtain ⟨x, y, z, w, rfl⟩ := split_quad p
    obtain ⟨u, v, r, s, rfl⟩ := split_quad q
    obtain ⟨hx, hy, hz, hw⟩ := dual_quad.mp hp
    obtain ⟨hu, hv, hr, hs⟩ := dual_quad.mp hq
    have eq : ∀ (x y z w u v r s d : Rat),
        x+y+(z+w) - d*(u+v+(r+s)) =
        (x-d*u)+(y-d*v)+((z-d*r)+(w-d*s)) := by intros; grind
    rw [eachBlock_quad, eachBlock_quad, dot_quad, dot_quad, eq]
    exact ((hf.pair hx hu).add (hf.pair hy hv)).add ((hf.pair hz hr).add (hf.pair hw hs))
  · intro p hp
    obtain ⟨x, y, z, w, rfl⟩ := split_quad p
    obtain ⟨hx, hy, hz, hw⟩ := dual_quad.mp hp
    obtain ⟨u, hu, xu⟩ := hf.onto _ hx
    obtain ⟨v, hv, yv⟩ := hf.onto _ hy
    obtain ⟨r, hr, zr⟩ := hf.onto _ hz
    obtain ⟨s, hs, ws⟩ := hf.onto _ hw
    refine ⟨quad u v r s, dual_quad.mpr ⟨hu, hv, hr, hs⟩, ?_⟩
    rw [eachBlock_quad, sub_quad, base_quad]
    exact ⟨xu, yv, zr, ws⟩

/-! ### Growth of the support product -/

def Spreads (L : IntLattice n) (s : Nat) (f : Rows k n → Rows k n) : Prop :=
  ∀ x, Dual L x → 0 < wt x → s ≤ wt x * wt (f x)

private theorem double_bound {h t v : Nat} (h₁ : s ≤ h * v) (h₂ : 2 * v ≤ t) :
    2 * s ≤ h * t := by
  calc
    _ ≤ 2 * (h * v) := Nat.mul_le_mul_left 2 h₁
    _ = h * (2 * v) := by rw [← Nat.mul_assoc, Nat.mul_comm 2 h, Nat.mul_assoc]
    _ ≤ h * t := Nat.mul_le_mul_left h h₂

/-- If two or more blocks are occupied, each of two contributes at least s
to the product. A single block instead benefits from the doubling estimate. -/
private theorem four_bounds {t x y z w : Nat} (h : 0 < x + y + (z + w))
    (hx : 0 < x → s ≤ x * t) (hy : 0 < y → s ≤ y * t)
    (hz : 0 < z → s ≤ z * t) (hw : 0 < w → s ≤ w * t)
    (dx : 0 < x → y = 0 → z = 0 → w = 0 → 2 * s ≤ x * t)
    (dy : 0 < y → x = 0 → z = 0 → w = 0 → 2 * s ≤ y * t)
    (dz : 0 < z → x = 0 → y = 0 → w = 0 → 2 * s ≤ z * t)
    (dw : 0 < w → x = 0 → y = 0 → z = 0 → 2 * s ≤ w * t) :
    2 * s ≤ (x + y + (z + w)) * t := by
  rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]
  omega

theorem Spreads.tensor (hf : Mixer L d f) (hs : Spreads L s f)
    (hm : Exponent L m) (hp : Parameters m a b c) :
    Spreads L (2*s) (fun p => quat a b c (eachBlock f p)) := by
  intro p hdual hn
  obtain ⟨x, y, z, w, rfl⟩ := split_quad p
  obtain ⟨hx, hy, hz, hw⟩ := dual_quad.mp hdual
  obtain ⟨xa, ya, za, wa⟩ :=
    quat_blocks_ge hm hp (hf.dual hx) (hf.dual hy) (hf.dual hz) (hf.dual hw)
  obtain ⟨xb, yb, zb, wb⟩ :=
    quat_one_block hm hp (hf.dual hx) (hf.dual hy) (hf.dual hz) (hf.dual hw)
  rw [wt_quad] at hn
  simp only [wt_quad, eachBlock_quad]
  have zero : ∀ {p}, wt p = 0 → Base (f p) := fun {_} h => hf.base (wt_zero.mp h)
  refine four_bounds hn
    (fun h => Nat.le_trans (hs x hx h) (Nat.mul_le_mul_left _ xa))
    (fun h => Nat.le_trans (hs y hy h) (Nat.mul_le_mul_left _ ya))
    (fun h => Nat.le_trans (hs z hz h) (Nat.mul_le_mul_left _ za))
    (fun h => Nat.le_trans (hs w hw h) (Nat.mul_le_mul_left _ wa)) ?_ ?_ ?_ ?_
  · exact fun h i j r => double_bound (hs x hx h) (xb (zero i) (zero j) (zero r))
  · exact fun h i j r => double_bound (hs y hy h) (yb (zero i) (zero j) (zero r))
  · exact fun h i j r => double_bound (hs z hz h) (zb (zero i) (zero j) (zero r))
  · exact fun h i j r => double_bound (hs w hw h) (wb (zero i) (zero j) (zero r))

theorem mixer_id (L : IntLattice n) (k : Nat) : Mixer L 1 (fun x : Rows k n => x) := by
  refine ⟨fun _ _ => rfl, fun {_} h => h, fun {_} h => h, ?_, ?_⟩
  · intro x y _ _
    rw [Rat.intCast_one, Rat.one_mul, Rat.sub_self]
    exact Integral.zero
  · intro y hy
    refine ⟨y, hy, ?_⟩
    have e : sub y y = zero k n := by
      funext i j; simp only [sub, subRat, zero, zeroRat, Rat.sub_self]
    rw [e]
    exact Base.zero_mem

/-- Equation (12.1), with the discriminant pairing identity and surjectivity. -/
theorem tensor (hm : Exponent L m) (j : Nat) :
    ∃ f : Rows (4^j) n → Rows (4^j) n,
      Mixer L ((-1)^j) f ∧ Spreads L (2^j) f := by
  obtain ⟨a, b, c, hd, hu⟩ := exists_quaternion_coefficients hm.pos
  have hp : Parameters m a b c := by
    refine ⟨?_, hu⟩
    have eq : factor a b c + 1 = a*a + b*b + c*c + 2 := by unfold factor; omega
    rw [eq]
    exact hd
  induction j with
  | zero =>
    refine ⟨fun x => x, mixer_id L _, fun x _ h => ?_⟩
    exact Nat.mul_pos h h
  | succ j ih =>
    obtain ⟨f, hf, hs⟩ := ih
    have hk : 4^(j+1) = four (4^j) := by rw [Nat.pow_succ]; unfold four; omega
    rw [hk, Int.pow_succ, Nat.pow_succ, Nat.mul_comm (2^j)]
    exact ⟨_, (quat_mixer hm hp _).comp hf.blocks, hs.tensor hf hm hp⟩

/-- An odd tensor power works for any prescribed support threshold. -/
theorem exists_mixer (hm : Exponent L m) (r : Nat) :
    ∃ k : Nat, 0 < k ∧ ∃ f : Rows k n → Rows k n,
      Mixer L (-1) f ∧ Spreads L (r*r+1) f := by
  let j := r*r*2+1
  obtain ⟨f, hf, hs⟩ := tensor hm j
  have hsign : (-1 : Int)^j = -1 := by
    unfold j
    rw [Int.pow_succ, Nat.mul_comm (r*r), Int.pow_mul, show (-1 : Int) ^ 2 = 1 by decide, Int.one_pow, Int.one_mul]
  rw [hsign] at hf
  have hlt : r*r < 2^j := Nat.lt_of_le_of_lt (by unfold j; omega) Nat.lt_two_pow_self
  exact ⟨_, Nat.pow_pos (by decide), f, hf, fun x hx h => Nat.le_trans hlt (hs x hx h)⟩

end FJ.Lattices.LongShadows.Transfer
