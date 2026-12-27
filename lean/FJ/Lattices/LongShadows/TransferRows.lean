import FJ.Lattices.LongShadows.Lattice

/-!
# Discriminant classes in orthogonal sums

We work with representatives in the dual lattice. A class vanishes when
its representative has integral coordinates. A common denominator of the
dual basis is an exponent, so no presentation of the finite quotient is
required.
-/

namespace FJ.Lattices.LongShadows.Transfer

open Classical

variable {n k l m : Nat} {L : IntLattice n}

/-- A rational number in the image of the integers. -/
def Integral (a : Rat) : Prop := ∃ z : Int, a = z

theorem Integral.zero : Integral 0 := ⟨0, rfl⟩

theorem Integral.add {a b : Rat} (ha : Integral a) (hb : Integral b) : Integral (a + b) := by
  obtain ⟨u, rfl⟩ := ha
  obtain ⟨v, rfl⟩ := hb
  exact ⟨u + v, (Rat.intCast_add _ _).symm⟩

theorem Integral.neg {a : Rat} (ha : Integral a) : Integral (-a) := by
  obtain ⟨u, rfl⟩ := ha
  exact ⟨-u, (Rat.intCast_neg _).symm⟩

theorem Integral.sub {a b : Rat} (ha : Integral a) (hb : Integral b) : Integral (a - b) := by
  obtain ⟨u, rfl⟩ := ha
  obtain ⟨v, rfl⟩ := hb
  exact ⟨u - v, (Rat.intCast_sub _ _).symm⟩

theorem Integral.mul (z : Int) {a : Rat} (ha : Integral a) : Integral (z * a) := by
  obtain ⟨u, rfl⟩ := ha
  exact ⟨z * u, (Rat.intCast_mul _ _).symm⟩

theorem Integral.sum {f : Fin k → Rat} (h : ∀ i, Integral (f i)) : Integral (sumFinRat f) := by
  refine ⟨sumFinInt (fun i => Classical.choose (h i)), ?_⟩
  rw [sumFinInt_cast_rat]
  exact sumFinRat_congr fun i => Classical.choose_spec (h i)

/-- Membership in the original lattice, in its given basis. -/
def Whole (x : RatVec n) : Prop := ∀ i, Integral (x i)

theorem Whole.of_int (v : IntVec n) : Whole (ofInt v) := fun i => ⟨v i, rfl⟩

theorem Whole.to_int {x : RatVec n} (hx : Whole x) : ∃ v, x = ofInt v :=
  ⟨fun i => Classical.choose (hx i), funext fun i => Classical.choose_spec (hx i)⟩

theorem Whole.zero : Whole (zeroRat n) := fun _ => Integral.zero

theorem Whole.add {x y : RatVec n} (hx : Whole x) (hy : Whole y) : Whole (addRat x y) :=
  fun i => (hx i).add (hy i)

theorem Whole.neg {x : RatVec n} (hx : Whole x) : Whole (negRat x) :=
  fun i => (hx i).neg

theorem Whole.sub {x y : RatVec n} (hx : Whole x) (hy : Whole y) : Whole (subRat x y) :=
  fun i => (hx i).sub (hy i)

theorem Whole.scale (z : Int) {x : RatVec n} (hx : Whole x) : Whole (smulRat z x) :=
  fun i => (hx i).mul z

theorem Whole.dual (L : IntLattice n) {x : RatVec n} (hx : Whole x) : L.DualMem x := by
  obtain ⟨v, rfl⟩ := hx.to_int
  exact fun w => ⟨L.dotI v w, L.dotQ_ofInt v w⟩

theorem dot_whole {x y : RatVec n} (hx : L.DualMem x) (hy : Whole y) :
    Integral (L.dotQ x y) := by
  obtain ⟨v, rfl⟩ := hy.to_int
  exact hx v

theorem dual_add {x y : RatVec n} (hx : L.DualMem x) (hy : L.DualMem y) :
    L.DualMem (addRat x y) := by
  intro v
  change Integral (L.bilin.dot _ _)
  rw [L.bilin.dot_add_left]
  exact Integral.add (hx v) (hy v)

theorem dual_scale (z : Int) {x : RatVec n} (hx : L.DualMem x) :
    L.DualMem (smulRat z x) := by
  intro v
  change Integral (L.bilin.dot _ _)
  rw [L.bilin.dot_smul_left]
  exact Integral.mul z (hx v)

theorem dual_neg {x : RatVec n} (hx : L.DualMem x) : L.DualMem (negRat x) := by
  intro v
  change Integral (L.bilin.dot _ _)
  rw [L.bilin.dot_neg_left]
  exact Integral.neg (hx v)

/-- Any common denominator of the dual suffices, including 1 in the unimodular case. -/
structure Exponent (L : IntLattice n) (m : Nat) : Prop where
  pos : 0 < m
  clears : ∀ {x}, L.DualMem x → Whole (smulRat m x)

theorem dual_basis_mem (L : IntLattice n) (i : Fin n) : L.DualMem (L.dualBasisVec i) := by
  intro v
  refine ⟨v i, ?_⟩
  exact (L.bilin.dot_comm _ _).trans (L.dualBasisVec_dot i _)

theorem exists_exponent (L : IntLattice n) : ∃ m, Exponent L m := by
  have clear : ∀ s : List (Fin n), ∃ m : Nat, 0 < m ∧
      ∀ i ∈ s, Whole (smulRat m (L.dualBasisVec i)) := by
    intro s
    induction s with
    | nil => exact ⟨1, Nat.one_pos, by simp⟩
    | cons i s ih =>
      obtain ⟨d, v, hd, hv⟩ := clear_denoms (L.dualBasisVec i)
      obtain ⟨e, he, hs⟩ := ih
      refine ⟨d * e, Nat.mul_pos hd he, fun j hj => ?_⟩
      rcases List.mem_cons.mp hj with rfl | hj
      · have h : Whole (smulRat d (L.dualBasisVec j)) := hv.symm ▸ Whole.of_int v
        have eq : smulRat (↑(d * e) : Rat) (L.dualBasisVec j) =
            smulRat e (smulRat d (L.dualBasisVec j)) := by
          funext u; simp only [smulRat, Rat.natCast_mul]; grind
        rw [eq]
        exact h.scale (e : Int)
      · have eq : smulRat (↑(d * e) : Rat) (L.dualBasisVec j) =
            smulRat d (smulRat e (L.dualBasisVec j)) := by
          funext u; simp only [smulRat, Rat.natCast_mul, Rat.mul_assoc]
        rw [eq]
        exact (hs j hj).scale (d : Int)
  obtain ⟨m, hm, h⟩ := clear (List.finRange n)
  refine ⟨m, hm, fun {x} hx i => ?_⟩
  have int : Integral (L.bilin.dot x (smulRat m (L.dualBasisVec i))) :=
    dot_whole hx (h i (List.mem_finRange _))
  rw [L.bilin.dot_smul_right] at int
  change Integral ((m : Rat) * L.dotQ x (L.dualBasisVec i)) at int
  rw [L.dualBasisVec_dot] at int
  exact int

theorem Exponent.pair (hm : Exponent L m) {x y : RatVec n}
    (hx : L.DualMem x) (hy : L.DualMem y) : Integral (m * L.dotQ x y) := by
  have h : Integral (L.bilin.dot x (smulRat m y)) := dot_whole hx (hm.clears hy)
  rw [L.bilin.dot_smul_right] at h
  exact h

theorem Exponent.multiple (hm : Exponent L m) {c : Int} (hc : (m : Int) ∣ c)
    {x : RatVec n} (hx : L.DualMem x) : Whole (smulRat c x) := by
  obtain ⟨z, rfl⟩ := hc
  have e : smulRat (↑((m : Int) * z) : Rat) x = smulRat z (smulRat m x) := by
    funext i; simp only [smulRat, Rat.intCast_mul, Rat.intCast_natCast]; grind
  rw [e]
  exact (hm.clears hx).scale z

theorem Exponent.unit (hm : Exponent L m) {a : Int}
    (ha : ∃ b c : Int, a * b + (m : Int) * c = 1)
    {x : RatVec n} (hx : L.DualMem x) (hax : Whole (smulRat a x)) : Whole x := by
  obtain ⟨b, c, hab⟩ := ha
  have h := congrArg (fun z : Int => (z : Rat)) hab
  simp only [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_natCast, Rat.intCast_one] at h
  have eq : addRat (smulRat b (smulRat a x)) (smulRat c (smulRat m x)) = x := by
    funext i; simp only [addRat, smulRat]
    calc
      _ = ((a : Rat) * b + (m : Rat) * c) * x i := by grind
      _ = x i := by rw [h, Rat.one_mul]
  exact eq ▸ (hax.scale b).add ((hm.clears hx).scale c)

/-! ### Concatenation and orthogonal pairing -/

variable {α : Type}

def join (x : Fin k → α) (y : Fin l → α) : Fin (k + l) → α :=
  Fin.addCases (motive := fun _ => α) x y

def left (p : Fin (k + l) → α) : Fin k → α := fun i => p (Fin.castAdd l i)
def right (p : Fin (k + l) → α) : Fin l → α := fun i => p (Fin.natAdd k i)

@[simp] theorem left_join (x : Fin k → α) (y : Fin l → α) : left (join x y) = x :=
  funext fun i => Fin.addCases_left (motive := fun _ => α) (right := y) i

@[simp] theorem right_join (x : Fin k → α) (y : Fin l → α) : right (join x y) = y :=
  funext fun i => Fin.addCases_right (motive := fun _ => α) (left := x) i

theorem join_parts (p : Fin (k + l) → α) : join (left p) (right p) = p := by
  funext i
  exact Fin.addCases (motive := fun i => join (left p) (right p) i = p i)
    (fun j => congrFun (left_join (left p) (right p)) j)
    (fun j => congrFun (right_join (left p) (right p)) j) i

theorem split_join (p : Fin (k + l) → α) :
    ∃ (x : Fin k → α) (y : Fin l → α), p = join x y :=
  ⟨left p, right p, (join_parts p).symm⟩

theorem join_ext {p q : Fin (k + l) → α} (hl : left p = left q) (hr : right p = right q) :
    p = q :=
  (join_parts p).symm.trans (by rw [hl, hr, join_parts])

theorem sumRat_split (p : RatVec (k + l)) :
    sumFinRat p = sumFinRat (left p) + sumFinRat (right p) := by
  induction l with
  | zero =>
    have hz : sumFinRat (right p) = 0 := rfl
    rw [hz, Rat.add_zero]
    exact sumFinRat_congr fun _ => rfl
  | succ l ih =>
    rw [sumFinRat_succ_last (n := k + l) p, sumFinRat_succ_last (right p),
        ih, Rat.add_assoc]
    rfl

theorem sumRat_le {f g : Fin k → Rat} (h : ∀ i, f i ≤ g i) :
    sumFinRat f ≤ sumFinRat g := by
  have hn := sumFinRat_nonneg (fun i => g i - f i) fun i => by have := h i; grind
  rw [sumFinRat_sub] at hn
  grind

/-- Rational representatives in the orthogonal sum of k copies of rank n. -/
abbrev Rows (k n : Nat) := Fin k → RatVec n

namespace Rows

def Base (x : Rows k n) : Prop := ∀ i, Whole (x i)
def Dual (L : IntLattice n) (x : Rows k n) : Prop := ∀ i, L.DualMem (x i)
def dot (L : IntLattice n) (x y : Rows k n) : Rat := sumFinRat fun i => L.bilin.dot (x i) (y i)
def zero (k n : Nat) : Rows k n := fun _ => zeroRat n
def add (x y : Rows k n) : Rows k n := fun i => addRat (x i) (y i)
def neg (x : Rows k n) : Rows k n := fun i => negRat (x i)
def sub (x y : Rows k n) : Rows k n := fun i => subRat (x i) (y i)
def scale (a : Rat) (x : Rows k n) : Rows k n := fun i => smulRat a (x i)

/-- A vector in the i-th summand. -/
def single (i : Fin k) (v : RatVec n) : Rows k n :=
  fun j => if j = i then v else zeroRat n

variable {x y z : Rows k n}

theorem Base.zero_mem : Base (zero k n) := fun _ => Whole.zero

theorem Base.add (hx : Base x) (hy : Base y) : Base (add x y) :=
  fun i => (hx i).add (hy i)

theorem Base.neg (hx : Base x) : Base (neg x) :=
  fun i => (hx i).neg

theorem Base.sub (hx : Base x) (hy : Base y) : Base (sub x y) :=
  fun i => (hx i).sub (hy i)

theorem Base.scale (a : Int) (hx : Base x) : Base (scale a x) :=
  fun i => (hx i).scale a

theorem Base.dual (L : IntLattice n) (hx : Base x) : Dual L x :=
  fun i => (hx i).dual L

theorem Base.single (i : Fin k) {v : RatVec n} (hv : Whole v) : Base (single i v) := by
  intro j
  unfold Rows.single
  split
  · exact hv
  · exact Whole.zero

theorem Dual.add (hx : Dual L x) (hy : Dual L y) : Dual L (add x y) :=
  fun i => dual_add (hx i) (hy i)

theorem Dual.neg (hx : Dual L x) : Dual L (neg x) :=
  fun i => dual_neg (hx i)

theorem Dual.scale (a : Int) (hx : Dual L x) : Dual L (scale a x) :=
  fun i => dual_scale a (hx i)

theorem Dual.single (i : Fin k) {v : RatVec n} (hv : L.DualMem v) : Dual L (single i v) := by
  intro j
  unfold Rows.single
  split
  · exact hv
  · exact Whole.zero.dual L

theorem dot_base (hx : Dual L x) (hy : Base y) : Integral (dot L x y) :=
  Integral.sum fun i => dot_whole (hx i) (hy i)

theorem dot_comm (L : IntLattice n) (x y : Rows k n) : dot L x y = dot L y x :=
  sumFinRat_congr fun _ => L.bilin.dot_comm _ _

theorem dot_add (L : IntLattice n) (x y z : Rows k n) :
    dot L (add x y) z = dot L x z + dot L y z := by
  simp only [dot, add, L.bilin.dot_add_left, sumFinRat_add]

theorem dot_add_right (L : IntLattice n) (x y z : Rows k n) :
    dot L x (add y z) = dot L x y + dot L x z := by
  simp only [dot, add, L.bilin.dot_add_right, sumFinRat_add]

theorem dot_sub (L : IntLattice n) (x y z : Rows k n) :
    dot L (sub x y) z = dot L x z - dot L y z := by
  simp only [dot, sub, L.bilin.dot_sub_left, sumFinRat_sub]

theorem dot_sub_right (L : IntLattice n) (x y z : Rows k n) :
    dot L x (sub y z) = dot L x y - dot L x z := by
  simp only [dot, sub, L.bilin.dot_sub_right, sumFinRat_sub]

theorem dot_scale (L : IntLattice n) (a : Rat) (x y : Rows k n) :
    dot L (scale a x) y = a * dot L x y := by
  simp only [dot, scale, L.bilin.dot_smul_left, sumFinRat_mul_left]

theorem dot_scale_right (L : IntLattice n) (a : Rat) (x y : Rows k n) :
    dot L x (scale a y) = a * dot L x y := by
  simp only [dot, scale, L.bilin.dot_smul_right, sumFinRat_mul_left]

theorem dot_single (L : IntLattice n) (x : Rows k n) (i : Fin k) (v : RatVec n) :
    dot L x (single i v) = L.dotQ (x i) v := by
  unfold dot
  rw [sumFinRat_congr (g := fun j => if j = i then L.bilin.dot (x j) v else 0)
      (fun j => by
        by_cases h : j = i
        · rw [if_pos h]; simp only [single, h, ↓reduceIte]
        · simp only [single, h, ↓reduceIte, L.bilin.dot_zero_right]), sumFinRat_single]

theorem dot_single_self (L : IntLattice n) (i : Fin k) (v : RatVec n) :
    dot L (single i v) (single i v) = L.normQ v := by
  rw [dot_single]
  simp only [single, ↓reduceIte]
  rfl

theorem dual_of_test (h : ∀ y, Base y → Integral (dot L x y)) : Dual L x := by
  intro i v
  have ht := h _ (Base.single i (Whole.of_int v))
  rw [dot_single] at ht
  exact ht

theorem base_of_test (h : ∀ y, Dual L y → Integral (dot L x y)) : Base x := by
  intro i j
  have ht := h _ (Dual.single i (dual_basis_mem L j))
  rw [dot_single, L.dualBasisVec_dot] at ht
  exact ht

theorem base_join {x : Rows k n} {y : Rows l n} : Base (join x y) ↔ Base x ∧ Base y := by
  constructor
  · intro h
    have hl : Base (left (join x y)) := fun i => h (Fin.castAdd l i)
    have hr : Base (right (join x y)) := fun i => h (Fin.natAdd k i)
    rw [left_join] at hl
    rw [right_join] at hr
    exact ⟨hl, hr⟩
  · rintro ⟨hx, hy⟩ i
    refine Fin.addCases (motive := fun j => Whole (join x y j)) ?_ ?_ i
    · intro j; change Whole (left (join x y) j); rw [left_join]; exact hx _
    · intro j; change Whole (right (join x y) j); rw [right_join]; exact hy _

theorem dual_join {x : Rows k n} {y : Rows l n} :
    Dual L (join x y) ↔ Dual L x ∧ Dual L y := by
  constructor
  · intro h
    have hl : Dual L (left (join x y)) := fun i => h (Fin.castAdd l i)
    have hr : Dual L (right (join x y)) := fun i => h (Fin.natAdd k i)
    rw [left_join] at hl
    rw [right_join] at hr
    exact ⟨hl, hr⟩
  · rintro ⟨hx, hy⟩ i
    refine Fin.addCases (motive := fun j => L.DualMem (join x y j)) ?_ ?_ i
    · intro j; change L.DualMem (left (join x y) j); rw [left_join]; exact hx _
    · intro j; change L.DualMem (right (join x y) j); rw [right_join]; exact hy _

theorem dot_join (L : IntLattice n) (x u : Rows k n) (y v : Rows l n) :
    dot L (join x y) (join u v) = dot L x u + dot L y v := by
  unfold dot
  rw [sumRat_split]
  change sumFinRat (fun i => L.bilin.dot (left (join x y) i) (left (join u v) i)) +
    sumFinRat (fun i => L.bilin.dot (right (join x y) i) (right (join u v) i)) = _
  rw [left_join, left_join, right_join, right_join]

theorem add_join (x u : Rows k n) (y v : Rows l n) :
    add (join x y) (join u v) = join (add x u) (add y v) := by
  apply join_ext
  · change add (left (join x y)) (left (join u v)) = _
    rw [left_join, left_join, left_join]
  · change add (right (join x y)) (right (join u v)) = _
    rw [right_join, right_join, right_join]

theorem neg_join (x : Rows k n) (y : Rows l n) :
    neg (join x y) = join (neg x) (neg y) := by
  apply join_ext
  · change neg (left (join x y)) = _
    rw [left_join, left_join]
  · change neg (right (join x y)) = _
    rw [right_join, right_join]

theorem scale_join (a : Rat) (x : Rows k n) (y : Rows l n) :
    scale a (join x y) = join (scale a x) (scale a y) := by
  apply join_ext
  · change scale a (left (join x y)) = _
    rw [left_join, left_join]
  · change scale a (right (join x y)) = _
    rw [right_join, right_join]

end Rows
/-! ### Support modulo the original lattice -/

def sumN : {r : Nat} → (Fin r → Nat) → Nat
  | 0, _ => 0
  | r + 1, f => sumN (fun i : Fin r => f i.castSucc) + f (Fin.last r)

theorem cast_sumN (f : Fin k → Nat) : (sumN f : Rat) = sumFinRat fun i => (f i : Rat) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [sumN, Rat.natCast_add, ih, sumFinRat_succ_last]

theorem sumN_add (f g : Fin k → Nat) : sumN (fun i => f i + g i) = sumN f + sumN g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [sumN]
    conv => rhs; rw [sumN]; rhs; rw [sumN]
    rw [ih]; omega

theorem sumN_le {f g : Fin k → Nat} (h : ∀ i, f i ≤ g i) : sumN f ≤ sumN g := by
  apply Rat.natCast_le_natCast.mp
  rw [cast_sumN, cast_sumN]
  exact sumRat_le fun i => Rat.natCast_le_natCast.mpr (h i)

theorem sumN_zero_iff (f : Fin k → Nat) : sumN f = 0 ↔ ∀ i, f i = 0 := by
  induction k with
  | zero => exact ⟨fun _ i => i.elim0, fun _ => rfl⟩
  | succ k ih =>
    rw [sumN, Nat.add_eq_zero_iff, ih]
    exact ⟨fun h i => Fin.lastCases (motive := fun j => f j = 0) h.2 h.1 i,
      fun h => ⟨fun _ => h _, h _⟩⟩

namespace Rows

noncomputable def occupied (v : RatVec n) : Nat := if Whole v then 0 else 1

/-- Number of components nonzero in the discriminant group. -/
noncomputable def wt (x : Rows k n) : Nat := sumN fun i => occupied (x i)

theorem occupied_zero {v : RatVec n} : occupied v = 0 ↔ Whole v := by
  unfold occupied
  split <;> simp_all

theorem wt_zero {x : Rows k n} : wt x = 0 ↔ Base x := by
  simp only [wt, sumN_zero_iff, occupied_zero, Base]

theorem occupied_le {v : RatVec n} : occupied v ≤ 1 := by
  unfold occupied; split <;> decide

theorem wt_join (x : Rows k n) (y : Rows l n) :
    wt (join x y) = wt x + wt y := by
  apply Rat.natCast_inj.mp
  unfold wt
  rw [Rat.natCast_add, cast_sumN, cast_sumN, cast_sumN, sumRat_split]
  change sumFinRat (fun i => (occupied (left (join x y) i) : Rat)) +
    sumFinRat (fun i => (occupied (right (join x y) i) : Rat)) = _
  rw [left_join, right_join]

theorem wt_eq_of_sub_base {x y : Rows k n} (h : Base (sub x y)) : wt x = wt y := by
  have heq : ∀ i, Whole (x i) ↔ Whole (y i) := by
    intro i
    constructor
    · intro hx
      have eq : subRat (x i) (subRat (x i) (y i)) = y i := by
        funext j; simp only [subRat]; grind
      exact eq ▸ hx.sub (h i)
    · intro hy
      have eq : addRat (subRat (x i) (y i)) (y i) = x i := by
        funext j; simp only [subRat, addRat]; grind
      exact eq ▸ (h i).add hy
  unfold wt
  apply congrArg sumN
  funext i; simp only [occupied, heq]

theorem occupied_cost (hm : Exponent L m) {v : RatVec n} (hv : L.DualMem v) :
    (occupied v : Rat) ≤ m * L.normQ v := by
  by_cases h : Whole v
  · rw [occupied_zero.mpr h]
    exact Rat.mul_nonneg (Rat.le_of_lt (rat_natCast_pos hm.pos)) (L.bilin.qform_nonneg _)
  · have hn : v ≠ zeroRat n := fun heq => h (heq.symm ▸ Whole.zero)
    have hpos : 0 < (m : Rat) * L.normQ v :=
      Rat.mul_pos (rat_natCast_pos hm.pos) (L.bilin.posDef v hn)
    obtain ⟨z, heq⟩ : Integral (m * L.normQ v) := hm.pair hv hv
    rw [heq] at hpos ⊢
    have hz : 1 ≤ z := Rat.intCast_pos.mp hpos
    exact Rat.le_trans (Rat.natCast_le_natCast.mpr occupied_le) (Rat.intCast_le_intCast.mpr hz)

theorem wt_cost (hm : Exponent L m) {x : Rows k n} (hx : Dual L x) :
    (wt x : Rat) ≤ m * dot L x x := by
  unfold wt dot
  rw [cast_sumN, ← sumFinRat_mul_left]
  exact sumRat_le fun i => occupied_cost hm (hx i)

end Rows
end FJ.Lattices.LongShadows.Transfer
