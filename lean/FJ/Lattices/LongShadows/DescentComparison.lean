import FJ.Lattices.LongShadows.DescentFischer

/-!
# Section 2. A one-class comparison

The two real coordinates of a unit complex assignment can lie in any
extension of the rationals. Their ordinary scalar products form a
symmetric matrix with diagonal one. The argument works for every such
matrix whose rows annihilate the required polynomial moments.

To stay over rational polynomials, regard the coefficients of the
pair-counting polynomial as a linear functional on rational test vectors.
Separate its kernel from the constant coefficient test. The resulting
rational polynomial has a nonzero constant coefficient and inherits the
two Taylor vanishing conditions.
-/

namespace FJ.Lattices.LongShadows

open Classical

/-- Rational coefficients inside a nonzero commutative ring. -/
structure RatEmbedding (R : Type u) [Lean.Grind.CommRing R] where
  cast : Rat → R
  map_zero : cast 0 = 0
  map_one : cast 1 = 1
  map_add : ∀ x y, cast (x + y) = cast x + cast y
  map_mul : ∀ x y, cast (x * y) = cast x * cast y
  nontrivial : (0 : R) ≠ 1

namespace RatEmbedding

def identity : RatEmbedding Rat :=
  ⟨id, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, by decide⟩

variable {R : Type u} [Lean.Grind.CommRing R] (ι : RatEmbedding R)

theorem map_ne_zero {x : Rat} (h : x ≠ 0) : ι.cast x ≠ 0 := by
  intro hz
  have hm := ι.map_mul x x⁻¹
  rw [Rat.mul_inv_cancel _ h, ι.map_one, hz, Lean.Grind.Semiring.zero_mul] at hm
  exact ι.nontrivial hm.symm

theorem map_sum {α : Type v} (xs : List α) (f : α → Rat) :
    ι.cast (sumListRat (xs.map f)) = (xs.map fun x => ι.cast (f x)).sum := by
  induction xs with
  | nil => exact ι.map_zero
  | cons x xs ih =>
    rw [List.map_cons, sumListRat_cons, ι.map_add, ih, List.map_cons, List.sum_cons]

end RatEmbedding

namespace IntLattice

variable {n : Nat} (L : IntLattice n)

theorem halfDiffNorm_comm (x y : IntVec n) : L.halfDiffNorm x y = L.halfDiffNorm y x := by
  unfold halfDiffNorm
  rw [L.normI_sub, L.normI_sub, L.dotI_comm x y]
  omega

theorem halfDiffNorm_eq_zero_iff {a x y : IntVec n}
    (hx : x ∈ L.shortestLifts a) (hy : y ∈ L.shortestLifts a) :
    L.halfDiffNorm x y = 0 ↔ x = y := by
  obtain ⟨p, rfl⟩ := SameMod2.trans (SameMod2.symm (L.mem_shortestLifts.mp hx).1)
    (L.mem_shortestLifts.mp hy).1
  have hdiff : subInt x (subInt x (smulInt 2 p)) = smulInt 2 p := by
    funext j; simp [subInt, smulInt]; omega
  unfold halfDiffNorm
  rw [hdiff, L.normI_smul]
  constructor
  · intro h
    have := L.normI_nonneg p
    have hp := (L.normI_eq_zero_iff p).mp (by omega)
    rw [hp]; funext j; simp [subInt, smulInt, zeroInt]
  · intro h
    have hp : p = zeroInt n := by
      funext j
      have := congrFun h j
      simp only [subInt, smulInt, zeroInt] at *
      omega
    rw [hp, (L.normI_eq_zero_iff _).mpr rfl]
    rfl

/-- With one lift fixed, each binomial coefficient of the half-difference
exponent is a polynomial test on the other lift. -/
theorem halfDiffNorm_binom {a x : IntVec n} (hx : x ∈ L.shortestLifts a) (k : Nat) :
    ∃ f : RatVec n → Rat, PolyFun n k f ∧
      ∀ y ∈ L.shortestLifts a, f (ofInt y) = (binomNat (L.halfDiffNorm x y) k : Rat) := by
  let F : RatVec n → Rat := fun z => (1 / 2) * ((L.normNat a : Rat) - L.dotQ z (ofInt x))
  have hF : PolyFun n 1 F :=
    PolyFun.smul (1 / 2) (PolyFun.sub (PolyFun.const 1 _) (PolyFun.dot_form L.bilin (ofInt x)))
  refine ⟨_, PolyFun.binom_comp hF k, ?_⟩
  intro y hy
  have h := L.halfDiff_add_halfSum hx hy
  have hi : L.dotI y x = (L.normNat a : Int) - 2 * (L.halfDiffNorm x y : Int) := by
    rw [L.dotI_comm y x]; omega
  have hr : F (ofInt y) = (L.halfDiffNorm x y : Rat) := by
    unfold F
    rw [L.dotQ_ofInt, hi, Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_natCast,
      Rat.intCast_natCast, Rat.intCast_ofNat]
    grind
  rw [hr, binomRat_nat]

/-- A rational subspace containing the tests from both Taylor expansions
but missing the constant coefficient test forces the degree bound. -/
private theorem binomial_orders_bound {D a b : Nat} {U : RatSubspace (D + 1)}
    (hU : IsRatSubspace U) (hne : ¬ U (unitRat 0))
    (hpos : ∀ k < a, U (fun j => (binomNat j.val k : Rat)))
    (hneg : ∀ k < b, U (fun j => (-1 : Rat) ^ j.val * (binomNat j.val k : Rat))) :
    a + b ≤ D := by
  obtain ⟨v, horth, hv⟩ := exists_orth_witness (SymBilin.std (D + 1)) hU hne
  let p := polyTrunc (D + 1) (fun j => if hj : j < D + 1 then v ⟨j, hj⟩ else 0)
  have hp : p.len ≤ D + 1 := polyTrunc_len_le _ _
  have hcoeff : ∀ j : Fin (D + 1), p.coeff j.val = v j := by
    intro j
    simp [p, polyTrunc_coeff, j.isLt]
  have hv0 : v 0 ≠ 0 := by
    have hz : (SymBilin.std (D + 1)).dot v (unitRat 0) = v 0 := by
      rw [SymBilin.std_dot, ← sumFinRat_single 0 v]
      apply sumFinRat_congr
      intro j
      by_cases hj : j = 0 <;> simp [unitRat, hj]
    rw [hz] at hv
    grind
  have hp0 : p ≠ 0 := by
    intro h
    apply hv0
    rw [← hcoeff 0, h, RatPoly.zero_coeff]
  have hplus : RatPoly.polyDvd ((RatPoly.X - 1) ^ a) p := by
    apply RatPoly.dvd_X_sub_one_pow_of_binom_zero p hp
    intro k hk
    have h := horth _ (hpos k hk)
    rw [SymBilin.std_dot] at h
    simp only [hcoeff]
    exact h
  have hminus : RatPoly.polyDvd ((RatPoly.X + 1) ^ b) p := by
    apply RatPoly.dvd_X_add_one_pow_of_binom_zero p hp
    intro k hk
    have h := horth _ (hneg k hk)
    rw [SymBilin.std_dot] at h
    simp only [hcoeff, Rat.mul_assoc]
    exact h
  have h := RatPoly.ord_one_add_ord_neg_one_le_deg hp0 hplus hminus
  unfold RatPoly.deg at h
  omega

section Sums

variable {R : Type u} [Lean.Grind.CommRing R] {α : Type v} {β : Type w}

private theorem map_sum_add (xs : List α) (f g : α → R) :
    (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp only [List.map_nil, List.sum_nil]; grind
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; grind

private theorem map_sum_mul (xs : List α) (c : R) (f : α → R) :
    (xs.map fun x => c * f x).sum = c * (xs.map f).sum := by
  induction xs with
  | nil => simp only [List.map_nil, List.sum_nil]; grind
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; grind

private theorem map_sum_zero (xs : List α) (f : α → R)
    (h : ∀ x ∈ xs, f x = 0) : (xs.map f).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, h x (by simp), ih (fun y hy => h y (by simp [hy]))]
    grind

private theorem map_sum_swap (xs : List α) (ys : List β) (f : α → β → R) :
    (xs.map fun x => (ys.map fun y => f x y).sum).sum =
      (ys.map fun y => (xs.map fun x => f x y).sum).sum := by
  induction xs with
  | nil =>
    symm
    exact map_sum_zero _ _ (fun _ _ => rfl)
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [map_sum_add]

/-- Vanishing of a weighted matrix sum is a rational linear condition on
its test vector, even when the weights have coefficients in a larger ring. -/
private theorem test_subspace (ι : RatEmbedding R) {m : Nat}
    (xs : List α) (j : α → α → Fin m) (W : α → α → R) :
    IsRatSubspace (fun z : RatVec m =>
      (xs.map fun x => (xs.map fun y => ι.cast (z (j x y)) * W x y).sum).sum = 0) := by
  constructor
  · apply map_sum_zero; intro x _
    apply map_sum_zero; intro y _
    rw [show zeroRat m (j x y) = 0 from rfl, ι.map_zero, Lean.Grind.Semiring.zero_mul]
  · intro u v hu hv
    simp only [addRat, ι.map_add, Lean.Grind.Semiring.right_distrib, map_sum_add]
    rw [hu, hv, Lean.Grind.Semiring.add_zero]
  · intro c u hu
    simp only [smulRat, ι.map_mul, Lean.Grind.Semiring.mul_assoc, map_sum_mul]
    rw [hu, Lean.Grind.Semiring.mul_zero]

end Sums

variable {R : Type u} [Lean.Grind.CommRing R]

/-- Comparison for symmetric matrices with diagonal one. For a unit
complex assignment take the scalar product of its two real coordinates.
No positivity or rank condition on the matrix is needed. -/
theorem oneClass_kernel_bound {a : IntVec n} (ha : L.IsShortest a)
    (ι : RatEmbedding R) (K : IntVec n → IntVec n → R)
    (hdiag : ∀ x ∈ L.shortestLifts a, K x x = 1)
    (hsym : ∀ x ∈ L.shortestLifts a, ∀ y ∈ L.shortestLifts a, K x y = K y x)
    {ρ : Nat}
    (hann : ∀ x ∈ L.shortestLifts a, ∀ d < ρ, ∀ f : RatVec n → Rat, PolyFun n d f →
      ((L.shortestLifts a).map fun y => ι.cast (f (ofInt y)) * K x y).sum = 0) :
    2 * ρ ≤ L.normNat a + L.sigma a := by
  let X := L.shortestLifts a
  let D := L.normNat a
  obtain ⟨Q, hQ, hQne⟩ := L.exists_twistedOrder_witness ha (SignChar.trivial n)
  simp only [twistedSign, SignChar.trivial, Rat.intCast_ofNat, Rat.mul_one] at hQne
  let j (x y : IntVec n) : Fin (D + 1) :=
    ⟨min (L.halfDiffNorm x y) D, by omega⟩
  have hj : ∀ x ∈ X, ∀ y ∈ X, (j x y).val = L.halfDiffNorm x y := by
    intro x hx y hy
    have := (L.halfDiff_add_halfSum hx hy).1
    exact Nat.min_eq_left (by omega)
  let W (x y : IntVec n) := ι.cast (L.ordinarySign a x * Q (ofInt x)) * K x y
  let U : RatSubspace (D + 1) := fun z =>
    (X.map fun x => (X.map fun y => ι.cast (z (j x y)) * W x y).sum).sum = 0
  have hU : IsRatSubspace U := test_subspace ι X j W

  -- On the diagonal the matrix disappears, leaving the ordinary witness.
  have h0 : ¬ U (unitRat 0) := by
    have hsingle : ∀ x ∈ X,
        (X.map fun y => ι.cast (unitRat 0 (j x y)) * W x y).sum =
          ι.cast (L.ordinarySign a x * Q (ofInt x)) := by
      intro x hx
      calc
        _ = (X.map fun y => ι.cast (if y = x then L.ordinarySign a x * Q (ofInt x) else 0)).sum := by
          apply congrArg List.sum
          apply List.map_congr_left
          intro y hy
          have hz : j x y = 0 ↔ y = x := by
            rw [Fin.ext_iff, hj x hx y hy, Fin.val_zero, L.halfDiffNorm_eq_zero_iff hx hy, eq_comm]
          unfold W unitRat
          by_cases h : y = x
          · rw [if_pos (hz.mpr h), if_pos h, h, hdiag x hx, ι.map_one]
            grind
          · rw [if_neg (fun h' => h (hz.mp h')), if_neg h, ι.map_zero, Lean.Grind.Semiring.zero_mul]
        _ = _ := by
          rw [← ι.map_sum, sumListRat_map_single X (L.shortestLifts_nodup a) x
            (fun _ => L.ordinarySign a x * Q (ofInt x)), if_pos hx]
    intro hz
    unfold U at hz
    rw [List.map_congr_left hsingle, ← ι.map_sum] at hz
    exact ι.map_ne_zero hQne hz

  -- At +1 the binomial test is a polynomial in the second lift.
  have hpos : ∀ k < ρ, U (fun i => (binomNat i.val k : Rat)) := by
    intro k hk
    apply map_sum_zero
    intro x hx
    obtain ⟨f, hf, he⟩ := L.halfDiffNorm_binom hx k
    calc
      _ = (X.map fun y => ι.cast (L.ordinarySign a x * Q (ofInt x)) *
            (ι.cast (f (ofInt y)) * K x y)).sum := by
        apply congrArg List.sum
        apply List.map_congr_left
        intro y hy
        dsimp only
        rw [hj x hx y hy, he y hy]
        unfold W
        grind
      _ = 0 := by rw [map_sum_mul, hann x hx k hk f hf, Lean.Grind.Semiring.mul_zero]

  -- At -1 the parity factor cancels the first sign. The witness Q costs
  -- exactly its degree, leaving the order below ρ - σ(a).
  have hneg : ∀ k < ρ - L.sigma a, U (fun i => (-1 : Rat) ^ i.val * (binomNat i.val k : Rat)) := by
    intro k hk
    unfold U
    rw [map_sum_swap]
    apply map_sum_zero
    intro y hy
    obtain ⟨f, hf, he⟩ := L.halfDiffNorm_binom hy k
    calc
      _ = (X.map fun x => ι.cast (L.ordinarySign a y) *
            (ι.cast (Q (ofInt x) * f (ofInt x)) * K y x)).sum := by
        apply congrArg List.sum
        apply List.map_congr_left
        intro x hx
        have hsq : L.ordinarySign a x * L.ordinarySign a x = 1 := by
          have h := (L.halfDiff_add_halfSum hx hx).2.2.symm
          rw [(L.halfDiffNorm_eq_zero_iff hx hx).mpr rfl] at h
          exact h
        have hsign : (-1 : Rat) ^ L.halfDiffNorm x y * L.ordinarySign a x = L.ordinarySign a y := by
          rw [(L.halfDiff_add_halfSum hx hy).2.2]
          grind
        unfold W
        dsimp only
        rw [hj x hx y hy, he x hx, L.halfDiffNorm_comm y x, hsym x hx y hy]
        have hsign' := congrArg ι.cast hsign
        rw [ι.map_mul] at hsign'
        rw [ι.map_mul, ι.map_mul, ι.map_mul]
        grind
      _ = 0 := by
        have hQ' : PolyFun n (L.sigma a) Q := hQ
        rw [map_sum_mul, hann y hy (L.sigma a + k) (by omega) _ (PolyFun.mul hQ' hf),
          Lean.Grind.Semiring.mul_zero]
  have := binomial_orders_bound hU h0 hpos hneg
  omega

/-- The two components of a complex moment vanish separately. Rational
tests include every monomial, so they suffice to determine the order. -/
def assignmentZeroMoment (a : IntVec n) (ι : RatEmbedding R)
    (μ : IntVec n → R × R) (f : RatVec n → Rat) : Prop :=
  ((L.shortestLifts a).map fun x => ι.cast (f (ofInt x)) * (μ x).1).sum = 0 ∧
  ((L.shortestLifts a).map fun x => ι.cast (f (ofInt x)) * (μ x).2).sum = 0

/-- The one-class comparison at the end of Section 2. Both bounds hold
for any lower bound on the order of the assignment. The unit condition
must hold on every shortest lift. -/
theorem oneClass_order_bound {a : IntVec n} (ha : L.IsShortest a)
    (ι : RatEmbedding R) (μ : IntVec n → R × R)
    (hunit : ∀ x ∈ L.shortestLifts a, (μ x).1 * (μ x).1 + (μ x).2 * (μ x).2 = 1)
    {ρ : Nat}
    (hann : ∀ d < ρ, ∀ f : RatVec n → Rat, PolyFun n d f → L.assignmentZeroMoment a ι μ f) :
    2 * ρ ≤ L.normNat a + L.sigma a ∧ ρ + L.loss a ≤ L.normNat a := by
  let K (x y : IntVec n) := (μ x).1 * (μ y).1 + (μ x).2 * (μ y).2
  have hsym : ∀ x ∈ L.shortestLifts a, ∀ y ∈ L.shortestLifts a, K x y = K y x := by
    intro x _ y _
    unfold K
    grind
  have hbound : 2 * ρ ≤ L.normNat a + L.sigma a := by
    apply L.oneClass_kernel_bound ha ι K hunit hsym
    intro x _ d hd f hf
    obtain ⟨hu, hv⟩ := hann d hd f hf
    calc
      _ = ((L.shortestLifts a).map fun y =>
          (μ x).1 * (ι.cast (f (ofInt y)) * (μ y).1) +
          (μ x).2 * (ι.cast (f (ofInt y)) * (μ y).2)).sum := by
        apply congrArg List.sum
        apply List.map_congr_left
        intro y _
        unfold K
        grind
      _ = 0 := by
        rw [map_sum_add, map_sum_mul, map_sum_mul, hu, hv]
        grind
  have := (L.sigma_parity ha).2
  exact ⟨hbound, by omega⟩

/-- A unit assignment has an actual first nonzero polynomial moment,
including on the zero class. -/
theorem exists_oneClass_order {a : IntVec n} (ha : L.IsShortest a)
    (ι : RatEmbedding R) (μ : IntVec n → R × R)
    (hunit : ∀ x ∈ L.shortestLifts a, (μ x).1 * (μ x).1 + (μ x).2 * (μ x).2 = 1) :
    ∃ ρ : Nat, (∃ f, PolyFun n ρ f ∧ ¬ L.assignmentZeroMoment a ι μ f) ∧
      (∀ d < ρ, ∀ f, PolyFun n d f → L.assignmentZeroMoment a ι μ f) ∧
      2 * ρ ≤ L.normNat a + L.sigma a ∧ ρ + L.loss a ≤ L.normNat a := by
  have hex : ∃ d : Nat, ∃ f, PolyFun n d f ∧ ¬ L.assignmentZeroMoment a ι μ f := by
    apply Classical.byContradiction
    intro h
    have hh := L.oneClass_order_bound ha ι μ hunit (ρ := L.normNat a + 1)
      (fun d _ f hf => Classical.byContradiction fun hz => h ⟨d, f, hf, hz⟩)
    omega
  obtain ⟨ρ, hρ, hmin⟩ := exists_min_nat _ hex
  have hv : ∀ d < ρ, ∀ f, PolyFun n d f → L.assignmentZeroMoment a ι μ f :=
    fun d hd f hf => Classical.byContradiction fun hz => hmin d hd ⟨f, hf, hz⟩
  exact ⟨ρ, hρ, hv, L.oneClass_order_bound ha ι μ hunit hv⟩

end IntLattice

end FJ.Lattices.LongShadows
