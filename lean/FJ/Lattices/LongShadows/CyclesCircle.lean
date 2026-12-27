import FJ.Lattices.LongShadows.Algebra

/-!
# Rational circle characters

Phases are rational numbers modulo one. In additive notation the two
signs are zero and `Circle.half`. Division by a nonzero integer always
has a solution, with a choice of two distinct roots for doubling.
-/

namespace FJ.Lattices.LongShadows

private def modOne : Setoid Rat where
  r x y := ∃ z : Int, x - y = (z : Rat)
  iseqv := by
    constructor
    · intro x
      exact ⟨0, by grind⟩
    · intro x y h
      obtain ⟨z, hz⟩ := h
      exact ⟨-z, by rw [Rat.intCast_neg, ← hz]; grind⟩
    · intro x y z h g
      obtain ⟨a, ha⟩ := h
      obtain ⟨b, hb⟩ := g
      exact ⟨a+b, by rw [Rat.intCast_add, ← ha, ← hb]; grind⟩

/-- Rational phases modulo one. -/
def Circle := Quotient modOne

namespace Circle

def ofRat (x : Rat) : Circle := Quotient.mk modOne x

theorem ofRat_eq_iff {x y : Rat} : ofRat x = ofRat y ↔ ∃ z : Int, x - y = (z : Rat) :=
  ⟨Quotient.exact, Quotient.sound (s := modOne) (a := x) (b := y)⟩

theorem exists_rep (x : Circle) : ∃ q : Rat, ofRat q = x :=
  Quotient.inductionOn x (fun q => ⟨q, rfl⟩)

noncomputable def rep (x : Circle) : Rat := Classical.choose (exists_rep x)

@[simp] theorem ofRat_rep (x : Circle) : ofRat (rep x) = x :=
  Classical.choose_spec (exists_rep x)

instance : Zero Circle := ⟨ofRat 0⟩

instance : Add Circle where
  add := Quotient.lift₂ (fun x y : Rat => ofRat (x + y)) (by
    intro x y x' y' hx hy
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    apply ofRat_eq_iff.mpr
    exact ⟨a+b, by rw [Rat.intCast_add, ← ha, ← hb]; grind⟩)

instance : Neg Circle where
  neg := Quotient.lift (fun x : Rat => ofRat (-x)) (by
    intro x y h
    obtain ⟨a, ha⟩ := h
    apply ofRat_eq_iff.mpr
    exact ⟨-a, by rw [Rat.intCast_neg, ← ha]; grind⟩)

instance : Sub Circle where
  sub x y := x + -y

instance : HMul Int Circle Circle where
  hMul n := Quotient.lift (fun x : Rat => ofRat ((n : Rat) * x)) (by
    intro x y h
    obtain ⟨a, ha⟩ := h
    apply ofRat_eq_iff.mpr
    exact ⟨n*a, by rw [Rat.intCast_mul, ← ha]; grind⟩)

@[simp] theorem ofRat_zero : ofRat 0 = 0 := rfl

theorem ofRat_eq_zero {x : Rat} : ofRat x = 0 ↔ ∃ z : Int, x = (z : Rat) := by
  change ofRat x = ofRat 0 ↔ _
  rw [ofRat_eq_iff, show x - 0 = x by grind]

@[simp] theorem ofRat_int (z : Int) : ofRat (z : Rat) = 0 :=
  ofRat_eq_zero.mpr ⟨z, rfl⟩

@[simp] theorem ofRat_one : ofRat 1 = 0 :=
  ofRat_eq_zero.mpr ⟨1, rfl⟩

theorem ofRat_add (x y : Rat) : ofRat (x + y) = ofRat x + ofRat y := rfl

theorem ofRat_neg (x : Rat) : ofRat (-x) = -ofRat x := rfl

theorem ofRat_sub (x y : Rat) : ofRat (x - y) = ofRat x - ofRat y := by
  rw [Rat.sub_eq_add_neg]; rfl

theorem ofRat_mul_int (n : Int) (x : Rat) : ofRat ((n : Rat) * x) = n * ofRat x := rfl

theorem ofRat_int_mul (x : Rat) (n : Int) : ofRat (x * (n : Rat)) = n * ofRat x := by
  rw [Rat.mul_comm]; rfl

@[simp] theorem add_zero (x : Circle) : x + 0 = x := by
  obtain ⟨q, rfl⟩ := exists_rep x
  rw [← ofRat_zero, ← ofRat_add, Rat.add_zero]

@[simp] theorem zero_add (x : Circle) : 0 + x = x := by
  obtain ⟨q, rfl⟩ := exists_rep x
  rw [← ofRat_zero, ← ofRat_add, Rat.zero_add]

theorem add_comm (x y : Circle) : x + y = y + x := by
  obtain ⟨a, rfl⟩ := exists_rep x
  obtain ⟨b, rfl⟩ := exists_rep y
  rw [← ofRat_add, ← ofRat_add, Rat.add_comm]

theorem add_assoc (x y z : Circle) : x + y + z = x + (y + z) := by
  obtain ⟨a, rfl⟩ := exists_rep x
  obtain ⟨b, rfl⟩ := exists_rep y
  obtain ⟨c, rfl⟩ := exists_rep z
  rw [← ofRat_add, ← ofRat_add, ← ofRat_add, ← ofRat_add, Rat.add_assoc]

instance : Std.Associative (α := Circle) (· + ·) := ⟨add_assoc⟩
instance : Std.Commutative (α := Circle) (· + ·) := ⟨add_comm⟩

@[simp] theorem add_neg (x : Circle) : x + -x = 0 := by
  obtain ⟨a, rfl⟩ := exists_rep x
  rw [← ofRat_neg, ← ofRat_add]
  exact ofRat_eq_zero.mpr ⟨0, by grind⟩

@[simp] theorem neg_add (x : Circle) : -x + x = 0 := by rw [add_comm, add_neg]

@[simp] theorem neg_zero : -(0 : Circle) = 0 := by
  rw [← ofRat_zero, ← ofRat_neg, Rat.neg_zero]

@[simp] theorem neg_neg (x : Circle) : - -x = x := by
  obtain ⟨a, rfl⟩ := exists_rep x
  rw [← ofRat_neg, ← ofRat_neg, Rat.neg_neg]

theorem neg_add_dist (x y : Circle) : -(x + y) = -x + -y := by
  obtain ⟨a, rfl⟩ := exists_rep x
  obtain ⟨b, rfl⟩ := exists_rep y
  rw [← ofRat_add, ← ofRat_neg, ← ofRat_neg, ← ofRat_neg, ← ofRat_add]
  congr 1; grind

theorem sub_eq_add_neg (x y : Circle) : x - y = x + -y := rfl

@[simp] theorem sub_self (x : Circle) : x - x = 0 := add_neg x
@[simp] theorem sub_zero (x : Circle) : x - 0 = x := by rw [sub_eq_add_neg, neg_zero, add_zero]
@[simp] theorem zero_sub (x : Circle) : 0 - x = -x := zero_add _

@[simp] theorem add_sub_cancel (x y : Circle) : x + y - y = x := by
  rw [sub_eq_add_neg, add_assoc, add_neg, add_zero]

@[simp] theorem sub_add_cancel (x y : Circle) : x - y + y = x := by
  rw [sub_eq_add_neg, add_assoc, neg_add, add_zero]

theorem sub_eq_zero {x y : Circle} : x - y = 0 ↔ x = y := by
  constructor
  · intro h
    rw [← sub_add_cancel x y, h, zero_add]
  · intro h; rw [h, sub_self]

theorem add_right_cancel {x y z : Circle} (h : x + z = y + z) : x = y := by
  rw [← add_sub_cancel x z, h, add_sub_cancel]

theorem add_left_cancel {x y z : Circle} (h : z + x = z + y) : x = y := by
  rw [add_comm z x, add_comm z y] at h
  exact add_right_cancel h

@[simp] theorem int_mul_zero (n : Int) : n * (0 : Circle) = 0 := by
  rw [← ofRat_zero, ← ofRat_mul_int, Rat.mul_zero]

@[simp] theorem zero_mul (x : Circle) : (0 : Int) * x = 0 := by
  obtain ⟨a, rfl⟩ := exists_rep x
  rw [← ofRat_mul_int, Rat.intCast_zero, Rat.zero_mul, ofRat_zero]

@[simp] theorem one_mul (x : Circle) : (1 : Int) * x = x := by
  obtain ⟨a, rfl⟩ := exists_rep x
  rw [← ofRat_mul_int, Rat.intCast_one, Rat.one_mul]

theorem int_mul_add (n : Int) (x y : Circle) : n * (x + y) = n * x + n * y := by
  obtain ⟨a, rfl⟩ := exists_rep x
  obtain ⟨b, rfl⟩ := exists_rep y
  rw [← ofRat_add, ← ofRat_mul_int, Rat.mul_add, ofRat_add, ofRat_mul_int, ofRat_mul_int]

theorem add_int_mul (n k : Int) (x : Circle) : (n + k) * x = n * x + k * x := by
  obtain ⟨a, rfl⟩ := exists_rep x
  rw [← ofRat_mul_int, Rat.intCast_add, Rat.add_mul, ofRat_add, ofRat_mul_int, ofRat_mul_int]

theorem mul_assoc (n k : Int) (x : Circle) : (n * k) * x = n * (k * x) := by
  obtain ⟨a, rfl⟩ := exists_rep x
  rw [← ofRat_mul_int, Rat.intCast_mul, Rat.mul_assoc, ofRat_mul_int, ofRat_mul_int]

theorem two_mul (x : Circle) : (2 : Int) * x = x + x := by
  change ((1 : Int) + 1) * x = _
  rw [add_int_mul, one_mul]

theorem exists_div (n : Int) (hn : n ≠ 0) (x : Circle) : ∃ y : Circle, n * y = x := by
  obtain ⟨q, rfl⟩ := exists_rep x
  exact ⟨ofRat (q / (n : Rat)), by
    rw [← ofRat_mul_int, Rat.mul_comm, Rat.div_mul_cancel (rat_intCast_ne_zero hn)]⟩

/-- The nontrivial sign. -/
def half : Circle := ofRat (1/2)

theorem half_ne_zero : half ≠ 0 := by
  intro h
  obtain ⟨z, hz⟩ := ofRat_eq_zero.mp h
  have he : z * 2 = 1 := by
    apply Rat.intCast_inj.mp
    rw [Rat.intCast_mul, ← hz]
    grind
  omega

@[simp] theorem half_add_half : half + half = 0 := by
  rw [half, ← ofRat_add]
  exact ofRat_eq_zero.mpr ⟨1, by grind⟩

@[simp] theorem neg_half : -half = half := by
  apply add_left_cancel (z := half)
  rw [add_neg, half_add_half]

theorem exists_nonzero_half (x : Circle) : ∃ y : Circle, y ≠ 0 ∧ y + y = x := by
  by_cases hx : x = 0
  · exact ⟨half, half_ne_zero, half_add_half.trans hx.symm⟩
  obtain ⟨y, hy⟩ := exists_div 2 (by decide) x
  rw [two_mul] at hy
  exact ⟨y, fun h => hx (by rw [← hy, h, add_zero]), hy⟩

end Circle
end FJ.Lattices.LongShadows
