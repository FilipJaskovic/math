import FJ.Lattices.LongShadows.TransferRows

/-!
# The four-block quaternion operator

The operator acts on the four outer blocks. Conjugation gives its
adjoint and the composite with that adjoint is an integer scalar.
These identities hold before passing to discriminant classes.
-/

namespace FJ.Lattices.LongShadows.Transfer

open Rows

variable {n k m : Nat} {L : IntLattice n}

/-- Size of four blocks of length k. -/
abbrev four (k : Nat) := (k + k) + (k + k)

def quad (x y z w : Rows k n) : Rows (four k) n :=
  join (join x y) (join z w)

theorem split_quad (p : Rows (four k) n) :
    ∃ (x y z w : Rows k n), p = quad x y z w := by
  obtain ⟨u, v, rfl⟩ := split_join p
  obtain ⟨x, y, rfl⟩ := split_join u
  obtain ⟨z, w, rfl⟩ := split_join v
  exact ⟨x, y, z, w, rfl⟩

theorem quad_inj {x y z w x' y' z' w' : Rows k n}
    (h : quad x y z w = quad x' y' z' w') :
    x = x' ∧ y = y' ∧ z = z' ∧ w = w' := by
  have hl := congrArg (fun p : Rows (four k) n => left p) h
  have hr := congrArg (fun p : Rows (four k) n => right p) h
  simp only [quad, left_join, right_join] at hl hr
  exact ⟨by simpa only [left_join] using congrArg left hl,
    by simpa only [right_join] using congrArg right hl,
    by simpa only [left_join] using congrArg left hr,
    by simpa only [right_join] using congrArg right hr⟩

theorem add_quad (x y z w x' y' z' w' : Rows k n) :
    add (quad x y z w) (quad x' y' z' w') =
    quad (add x x') (add y y') (add z z') (add w w') := by
  simp only [quad, add_join]

theorem sub_quad (x y z w x' y' z' w' : Rows k n) :
    sub (quad x y z w) (quad x' y' z' w') =
    quad (sub x x') (sub y y') (sub z z') (sub w w') := by
  have e : ∀ {k} (p q : Rows k n), sub p q = add p (neg q) := by
    intro k p q; funext i j; simp only [sub, add, neg, subRat, addRat, negRat]; grind
  simp only [e, quad, neg_join, add_join]

theorem scale_quad (d : Rat) (x y z w : Rows k n) :
    scale d (quad x y z w) = quad (scale d x) (scale d y) (scale d z) (scale d w) := by
  simp only [quad, scale_join]

theorem dot_quad (L : IntLattice n) (x y z w x' y' z' w' : Rows k n) :
    dot L (quad x y z w) (quad x' y' z' w') =
      dot L x x' + dot L y y' + (dot L z z' + dot L w w') := by
  simp only [quad, dot_join]

theorem dual_quad {x y z w : Rows k n} :
    Dual L (quad x y z w) ↔ Dual L x ∧ Dual L y ∧ Dual L z ∧ Dual L w := by
  simp only [quad, dual_join, and_assoc]

theorem base_quad {x y z w : Rows k n} :
    Base (quad x y z w) ↔ Base x ∧ Base y ∧ Base z ∧ Base w := by
  simp only [quad, base_join, and_assoc]

theorem wt_quad (x y z w : Rows k n) :
    wt (quad x y z w) = wt x + wt y + (wt z + wt w) := by
  simp only [quad, wt_join]

/-- Row with coefficients (1, a, b, c). -/
def linear (a b c : Int) (x y z w : Rows k n) : Rows k n :=
  add (add x (scale a y)) (add (scale b z) (scale c w))

theorem linear_base {x y z w : Rows k n} (a b c : Int)
    (hx : Base x) (hy : Base y) (hz : Base z) (hw : Base w) :
    Base (linear a b c x y z w) :=
  (hx.add (hy.scale a)).add ((hz.scale b).add (hw.scale c))

theorem linear_dual {x y z w : Rows k n} (a b c : Int)
    (hx : Dual L x) (hy : Dual L y) (hz : Dual L z) (hw : Dual L w) :
    Dual L (linear a b c x y z w) :=
  (hx.add (hy.scale a)).add ((hz.scale b).add (hw.scale c))

theorem linear_add (a b c : Int) (x y z w x' y' z' w' : Rows k n) :
    linear a b c (add x x') (add y y') (add z z') (add w w') =
    add (linear a b c x y z w) (linear a b c x' y' z' w') := by
  funext i j
  simp only [linear, add, addRat, scale, smulRat]
  grind

/-- Left multiplication by the quaternion (1, a, b, c). -/
def quat (a b c : Int) (p : Rows (four k) n) : Rows (four k) n :=
  let x := left (left p)
  let y := right (left p)
  let z := left (right p)
  let w := right (right p)
  quad (linear (-a) (-b) (-c) x y z w) (linear a (-c) b y x z w)
    (linear (-a) b c z w x y) (linear a c (-b) w z x y)

theorem quat_quad (a b c : Int) (x y z w : Rows k n) :
    quat a b c (quad x y z w) =
    quad (linear (-a) (-b) (-c) x y z w) (linear a (-c) b y x z w)
      (linear (-a) b c z w x y) (linear a c (-b) w z x y) := by
  simp only [quat, quad, left_join, right_join]

theorem quat_add (a b c : Int) (p q : Rows (four k) n) :
    quat a b c (add p q) = add (quat a b c p) (quat a b c q) := by
  obtain ⟨x, y, z, w, rfl⟩ := split_quad p
  obtain ⟨u, v, r, s, rfl⟩ := split_quad q
  simp only [add_quad, quat_quad, linear_add]

theorem quat_base (a b c : Int) {p : Rows (four k) n} (h : Base p) :
    Base (quat a b c p) := by
  obtain ⟨x, y, z, w, rfl⟩ := split_quad p
  obtain ⟨hx, hy, hz, hw⟩ := base_quad.mp h
  rw [quat_quad, base_quad]
  exact ⟨linear_base _ _ _ hx hy hz hw, linear_base _ _ _ hy hx hz hw,
    linear_base _ _ _ hz hw hx hy, linear_base _ _ _ hw hz hx hy⟩

theorem quat_dual (a b c : Int) {p : Rows (four k) n} (h : Dual L p) :
    Dual L (quat a b c p) := by
  obtain ⟨x, y, z, w, rfl⟩ := split_quad p
  obtain ⟨hx, hy, hz, hw⟩ := dual_quad.mp h
  rw [quat_quad, dual_quad]
  exact ⟨linear_dual _ _ _ hx hy hz hw, linear_dual _ _ _ hy hx hz hw,
    linear_dual _ _ _ hz hw hx hy, linear_dual _ _ _ hw hz hx hy⟩

def factor (a b c : Int) : Int := a*a + b*b + c*c + 1

theorem quat_adjoint (L : IntLattice n) (a b c : Int) (p q : Rows (four k) n) :
    dot L (quat a b c p) q = dot L p (quat (-a) (-b) (-c) q) := by
  obtain ⟨x, y, z, w, rfl⟩ := split_quad p
  obtain ⟨u, v, r, s, rfl⟩ := split_quad q
  simp only [quat_quad, dot_quad, linear, dot_add, dot_add_right, dot_scale,
    dot_scale_right, Rat.intCast_neg]
  grind

theorem quat_conjugate (a b c : Int) (p : Rows (four k) n) :
    quat (-a) (-b) (-c) (quat a b c p) = scale (factor a b c) p := by
  obtain ⟨x, y, z, w, rfl⟩ := split_quad p
  rw [quat_quad, quat_quad, scale_quad]
  congr 1 <;> funext i j <;>
    simp only [linear, add, addRat, scale, smulRat, factor, Rat.intCast_add,
      Rat.intCast_mul, Rat.intCast_neg, Rat.intCast_one] <;> grind

theorem quat_conjugate_right (a b c : Int) (p : Rows (four k) n) :
    quat a b c (quat (-a) (-b) (-c) p) = scale (factor a b c) p := by
  have h := quat_conjugate (-a) (-b) (-c) p
  simpa only [Int.neg_neg, factor, Int.neg_mul_neg] using h

theorem quat_dot (L : IntLattice n) (a b c : Int) (p q : Rows (four k) n) :
    dot L (quat a b c p) (quat a b c q) = factor a b c * dot L p q := by
  rw [quat_adjoint, quat_conjugate, dot_scale_right]

/-! ### Support estimates in one layer -/

def UnitMod (m : Nat) (a : Int) : Prop := ∃ b c : Int, a*b + (m : Int)*c = 1

theorem UnitMod.neg {a : Int} (h : UnitMod m a) : UnitMod m (-a) := by
  obtain ⟨b, c, hb⟩ := h
  exact ⟨-b, c, by rw [Int.neg_mul_neg, hb]⟩

/-- The diagonal coefficient and the second coefficient are units. -/
structure Parameters (m : Nat) (a b c : Int) : Prop where
  minus : (m : Int) ∣ factor a b c + 1
  unit : UnitMod m a

variable {a b c : Int} {x y z w : Rows k n}

theorem Parameters.factor_unit (hp : Parameters m a b c) : UnitMod m (factor a b c) := by
  obtain ⟨d, hd⟩ := hp.minus
  exact ⟨-1, d, by rw [← hd]; omega⟩

theorem wt_scale_unit (hm : Exponent L m) (ha : UnitMod m a) (hx : Dual L x) :
    wt (scale a x) = wt x := by
  unfold wt
  apply congrArg sumN
  funext i
  have hi : Whole (scale a x i) ↔ Whole (x i) :=
    ⟨fun h => hm.unit ha (hx i) h, fun h => h.scale a⟩
  unfold occupied
  by_cases h : Whole (x i)
  · rw [if_pos (hi.mpr h), if_pos h]
  · rw [if_neg (fun e => h (hi.mp e)), if_neg h]

theorem wt_linear_le (a b c : Int) (x y z w : Rows k n) :
    wt (linear a b c x y z w) ≤ wt x + wt y + (wt z + wt w) := by
  unfold wt
  rw [← sumN_add, ← sumN_add, ← sumN_add]
  apply sumN_le
  intro i
  by_cases h : occupied (x i) + occupied (y i) + (occupied (z i) + occupied (w i)) = 0
  · have hx : Whole (x i) := occupied_zero.mp (by omega)
    have hy : Whole (y i) := occupied_zero.mp (by omega)
    have hz : Whole (z i) := occupied_zero.mp (by omega)
    have hw : Whole (w i) := occupied_zero.mp (by omega)
    have he : Whole (linear a b c x y z w i) :=
      (hx.add (hy.scale a)).add ((hz.scale b).add (hw.scale c))
    rw [occupied_zero.mpr he]; exact Nat.zero_le _
  · exact Nat.le_trans occupied_le (by omega)

theorem wt_linear_first (a b c : Int) (x : Rows k n) (hy : Base y) (hz : Base z) (hw : Base w) :
    wt (linear a b c x y z w) = wt x := by
  apply wt_eq_of_sub_base
  have eq : sub (linear a b c x y z w) x =
      add (scale a y) (add (scale b z) (scale c w)) := by
    funext i j; simp only [sub, subRat, linear, add, addRat, scale, smulRat]; grind
  rw [eq]
  exact (hy.scale a).add ((hz.scale b).add (hw.scale c))

theorem wt_linear_second (hm : Exponent L m) (ha : UnitMod m a) (b c : Int)
    (hx : Base x) (hy : Dual L y) (hz : Base z) (hw : Base w) :
    wt (linear a b c x y z w) = wt y := by
  refine Eq.trans ?_ (wt_scale_unit hm ha hy)
  apply wt_eq_of_sub_base
  have eq : sub (linear a b c x y z w) (scale a y) =
      add x (add (scale b z) (scale c w)) := by
    funext i j; simp only [sub, subRat, linear, add, addRat, scale, smulRat]; grind
  rw [eq]
  exact hx.add ((hz.scale b).add (hw.scale c))

/-- Each output block lies over the union of the four input supports. -/
theorem quat_blocks_le (a b c : Int) (p : Rows (four k) n) :
    let q := quat a b c p
    wt (left (left q)) ≤ wt p ∧ wt (right (left q)) ≤ wt p ∧
    wt (left (right q)) ≤ wt p ∧ wt (right (right q)) ≤ wt p := by
  obtain ⟨u, v, r, s, rfl⟩ := split_quad p
  rw [quat_quad, wt_quad]
  simp only [quad, left_join, right_join]
  have h₁ := wt_linear_le (-a) (-b) (-c) u v r s
  have h₂ := wt_linear_le a (-c) b v u r s
  have h₃ := wt_linear_le (-a) b c r s u v
  have h₄ := wt_linear_le a c (-b) s r u v
  omega

/-- Conjugate multiplication recovers each input support up to a unit. -/
theorem quat_blocks_ge (hm : Exponent L m) (hp : Parameters m a b c)
    (hx : Dual L x) (hy : Dual L y) (hz : Dual L z) (hw : Dual L w) :
    let t := wt (quat a b c (quad x y z w))
    wt x ≤ t ∧ wt y ≤ t ∧ wt z ≤ t ∧ wt w ≤ t := by
  have h := quat_blocks_le (-a) (-b) (-c) (quat a b c (quad x y z w))
  rw [quat_conjugate, scale_quad] at h
  simpa only [quad, left_join, right_join, wt_scale_unit hm hp.factor_unit hx,
    wt_scale_unit hm hp.factor_unit hy, wt_scale_unit hm hp.factor_unit hz,
    wt_scale_unit hm hp.factor_unit hw] using h

/-- A single occupied block produces two disjoint copies of its support. -/
theorem quat_one_block (hm : Exponent L m) (hp : Parameters m a b c)
    (hx : Dual L x) (hy : Dual L y) (hz : Dual L z) (hw : Dual L w) :
    let t := wt (quat a b c (quad x y z w))
    (Base y → Base z → Base w → 2 * wt x ≤ t) ∧
    (Base x → Base z → Base w → 2 * wt y ≤ t) ∧
    (Base x → Base y → Base w → 2 * wt z ≤ t) ∧
    (Base x → Base y → Base z → 2 * wt w ≤ t) := by
  rw [quat_quad, wt_quad]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro by' bz bw
    rw [wt_linear_first _ _ _ x by' bz bw, wt_linear_second hm hp.unit _ _ by' hx bz bw]
    omega
  · intro bx bz bw
    rw [wt_linear_second hm hp.unit.neg _ _ bx hy bz bw, wt_linear_first _ _ _ y bx bz bw]
    omega
  · intro bx by' bw
    rw [wt_linear_first _ _ _ z bw bx by', wt_linear_second hm hp.unit _ _ bw hz bx by']
    omega
  · intro bx by' bz
    rw [wt_linear_second hm hp.unit.neg _ _ bz hw bx by', wt_linear_first _ _ _ w bz bx by']
    omega

end FJ.Lattices.LongShadows.Transfer
