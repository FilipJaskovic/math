import FJ.Lattices.LongShadows.Lattice

/-!
# Section 2. Ordered pairs and the Fischer norm

Compare the signed exponential sum of two shortest lifts with the sum of
squares of their moments. Truncated series suffice for the first surviving
coefficient. The resulting formula for the leading coefficient of
`H_d(X, S - X)` holds for every rational `S`.
-/

namespace FJ.Lattices.LongShadows

open Classical

/-- Bijection reindexing for `sumFinRat`. -/
theorem sumFinRat_bij {n : Nat} (fwd bwd : Fin n → Fin n)
    (hlr : ∀ i, bwd (fwd i) = i) (hrl : ∀ j, fwd (bwd j) = j)
    {f g : Fin n → Rat} (hfg : ∀ i, f i = g (fwd i)) :
    sumFinRat f = sumFinRat g :=
  sumListRat_map_bij (List.finRange n) (List.finRange n)
    (List.nodup_finRange n) (List.nodup_finRange n)
    fwd bwd (fun _ _ => List.mem_finRange _) (fun _ _ => List.mem_finRange _)
    (fun i _ => hlr i) (fun j _ => hrl j) f g (fun i _ => hfg i)

/-- Symmetry of binomial coefficients `C(n, n - k) = C(n, k)`. -/
theorem binomNat_sym {n k : Nat} (hk : k ≤ n) : binomNat n (n - k) = binomNat n k := by
  have h1 := binomNat_fact n k hk
  have h2 := binomNat_fact n (n - k) (by omega)
  have hsub : n - (n - k) = k := by omega
  rw [hsub] at h2
  have hfp : 0 < factNat k * factNat (n - k) := Nat.mul_pos (factNat_pos _) (factNat_pos _)
  have hcomm : factNat (n - k) * factNat k = factNat k * factNat (n - k) := Nat.mul_comm _ _
  have heq : binomNat n (n - k) * (factNat k * factNat (n - k)) =
      binomNat n k * (factNat k * factNat (n - k)) := by
    rw [← hcomm, h2, hcomm, h1]
  exact Nat.eq_of_mul_eq_mul_right hfp heq

/-- Index shift for `sumFinRat`: summing `g (base + s)` over `s ≤ M` equals summing
`if base ≤ i ∧ i - base ≤ M then g i else 0` over `i ≤ N` (for `base + M ≤ N`). -/
theorem sumFinRat_shift {M base N : Nat} (hMb : base + M ≤ N) (g : Nat → Rat) :
    sumFinRat (fun s : Fin (M + 1) => g (base + s.val)) =
    sumFinRat (fun i : Fin (N + 1) => if base ≤ i.val ∧ i.val - base ≤ M then g i.val else 0) := by
  have h1 : sumFinRat (fun i : Fin (N + 1) => if base ≤ i.val ∧ i.val - base ≤ M then g i.val else 0) =
      sumFinRat (fun s : Fin (N + 1) => if s.val ≤ M then g (base + s.val) else 0) := by
    let fwd : Fin (N + 1) → Fin (N + 1) := fun i =>
      if h : base ≤ i.val then ⟨i.val - base, by omega⟩ else ⟨N + 1 - base + i.val, by omega⟩
    let bwd : Fin (N + 1) → Fin (N + 1) := fun s =>
      if h : s.val ≤ N - base then ⟨base + s.val, by omega⟩ else ⟨s.val - (N + 1 - base), by omega⟩
    apply sumFinRat_bij fwd bwd
    · intro i; unfold fwd bwd
      by_cases h : base ≤ i.val
      · simp only [h, dite_true]; have h2 : i.val - base ≤ N - base := by omega
        simp only [h2, dite_true]; apply Fin.ext; dsimp only; omega
      · simp only [h, dite_false]; have h2 : ¬(N + 1 - base + i.val ≤ N - base) := by omega
        simp only [h2, dite_false]; apply Fin.ext; dsimp only; omega
    · intro s; unfold fwd bwd
      by_cases h : s.val ≤ N - base
      · simp only [h, dite_true]; have h2 : base ≤ base + s.val := by omega
        simp only [h2, dite_true]; apply Fin.ext; dsimp only; omega
      · simp only [h, dite_false]; have h2 : ¬(base ≤ s.val - (N + 1 - base)) := by omega
        simp only [h2, dite_false]; apply Fin.ext; dsimp only; omega
    · intro i; unfold fwd
      by_cases h : base ≤ i.val
      · simp only [h, dite_true, true_and]
        by_cases h2 : i.val - base ≤ M
        · simp only [h2, ite_true]; congr 1; omega
        · simp only [h2, ite_false]
      · have h2 : ¬(N + 1 - base + i.val ≤ M) := by omega
        simp only [h, h2, dite_false, false_and, ite_false]
  rw [h1, sumFinRat_truncate (A := M + 1) (B := N + 1) (by omega)
    (fun s => if s.val ≤ M then g (base + s.val) else 0)
    (fun s hs => by rw [if_neg (by omega)])]
  apply sumFinRat_congr; intro s; rw [if_pos (show s.val ≤ M by omega)]

/-- Truncated polynomial from a coefficient function `c : Nat → Rat` with bound `B`. -/
def polyTrunc (B : Nat) (c : Nat → Rat) : RatPoly :=
  RatPoly.ofBound (fun k => if k < B then c k else 0) B (fun _ hk => if_neg (by omega))

theorem polyTrunc_len_le (B : Nat) (c : Nat → Rat) : (polyTrunc B c).len ≤ B :=
  RatPoly.ofBound_len_le _ _ _

theorem polyTrunc_coeff (B : Nat) (c : Nat → Rat) (k : Nat) :
    (polyTrunc B c).coeff k = if k < B then c k else 0 := by
  unfold polyTrunc
  rw [RatPoly.ofBound_coeff]


theorem poly_sub_add_cancel (p q : RatPoly) : (p - q) + q = p := by
  apply RatPoly.ext; intro k
  simp [RatPoly.add_coeff, RatPoly.sub_coeff]; grind
theorem poly_eq_of_eval_eq {p q : RatPoly} (h : ∀ x : Rat, p.eval x = q.eval x) : p = q := by
  have hdiff : p - q = 0 := RatPoly.eq_zero_of_eval_all (p - q) (fun x => by
    rw [RatPoly.eval_sub, h x]; grind)
  apply RatPoly.ext; intro k
  have hk := congrArg (fun r => r.coeff k) hdiff
  rw [RatPoly.sub_coeff, RatPoly.zero_coeff] at hk; grind

/-- All index tuples `Fin j → Fin n`. -/
def allIdx (n : Nat) : (j : Nat) → List (Fin j → Fin n)
  | 0 => [fun i => Fin.elim0 i]
  | j + 1 => (List.finRange n).flatMap fun a => (allIdx n j).map fun f => Fin.cases a f

/-! ### Auxiliary Algebraic Helpers for `FPS` and `RatPoly` -/

namespace FPS

def sumList {m : Nat} {α : Type _} (l : List α) (f : α → FPS m) : FPS m :=
  fun k => sumListRat (l.map fun a => f a k)

def sumFin {m k : Nat} (f : Fin k → FPS m) : FPS m :=
  sumList (List.finRange k) f

theorem sumList_nil {m : Nat} {α : Type _} (f : α → FPS m) :
    sumList ([] : List α) f = zero m := by
  funext k; rfl

theorem sumList_cons {m : Nat} {α : Type _} (a : α) (l : List α) (f : α → FPS m) :
    sumList (a :: l) f = add (f a) (sumList l f) := by
  funext k; simp [sumList, add]

theorem mul_sumList_left {m : Nat} {α : Type _} (l : List α) (f : α → FPS m) (g : FPS m) :
    mul (sumList l f) g = sumList l (fun a => mul (f a) g) := by
  induction l with
  | nil =>
    funext k; unfold sumList mul
    exact sumFinRat_zero _ (fun _ => by simp)
  | cons a l ih =>
    rw [sumList_cons, sumList_cons, add_mul, ih]

theorem mul_sumList_right {m : Nat} {α : Type _} (g : FPS m) (l : List α) (f : α → FPS m) :
    mul g (sumList l f) = sumList l (fun a => mul g (f a)) := by
  induction l with
  | nil =>
    funext k; unfold sumList mul
    exact sumFinRat_zero _ (fun _ => by simp)
  | cons a l ih =>
    rw [sumList_cons, sumList_cons, mul_add, ih]

theorem mul_comm {m : Nat} (f g : FPS m) : mul f g = mul g f := by
  funext k; unfold mul
  apply sumFinRat_bij (fun j => ⟨k.val - j.val, by omega⟩) (fun j => ⟨k.val - j.val, by omega⟩)
    (fun j => Fin.ext (by simp; omega)) (fun j => Fin.ext (by simp; omega))
  intro j
  have h1 : (⟨k.val - (k.val - j.val), by omega⟩ : Fin m) = ⟨j.val, by omega⟩ := Fin.ext (by simp; omega)
  have h2 : (⟨k.val - j.val, by omega⟩ : Fin m) = ⟨k.val - j.val, by omega⟩ := rfl
  rw [h1]; grind

theorem mul_assoc {m : Nat} (f g h : FPS m) : mul (mul f g) h = mul f (mul g h) := by
  funext k; unfold mul
  -- Both sides equal `∑_{a+b+c = k} f a * g b * h c`.
  -- Rewrite LHS as double sum over `s ≤ k`, `a ≤ s` with `b = s - a`, `c = k - s`
  -- Rewrite RHS as double sum over `a ≤ k`, `b ≤ k - a` with `c = k - a - b`
  have hpadL : sumFinRat (fun s : Fin (k.val + 1) =>
      sumFinRat (fun a : Fin (s.val + 1) => f ⟨a.val, by omega⟩ * g ⟨s.val - a.val, by omega⟩) *
      h ⟨k.val - s.val, by omega⟩) =
      sumFinRat (fun s : Fin (k.val + 1) =>
        sumFinRat (fun a : Fin (k.val + 1) =>
          if ha : a.val ≤ s.val then
            f ⟨a.val, by omega⟩ * g ⟨s.val - a.val, by omega⟩ * h ⟨k.val - s.val, by omega⟩
          else 0)) := by
    apply sumFinRat_congr; intro s
    rw [← sumFinRat_mul_right]
    rw [sumFinRat_truncate (A := s.val + 1) (B := k.val + 1) (by omega)
      (fun a => if ha : a.val ≤ s.val then
          f ⟨a.val, by omega⟩ * g ⟨s.val - a.val, by omega⟩ * h ⟨k.val - s.val, by omega⟩
        else 0)
      (fun a ha => by rw [dif_neg (by omega)])]
    apply sumFinRat_congr; intro a
    have hle : a.val ≤ s.val := by omega
    simp [hle]
  have hpadR : sumFinRat (fun a : Fin (k.val + 1) =>
      f ⟨a.val, by omega⟩ *
      sumFinRat (fun b : Fin (k.val - a.val + 1) => g ⟨b.val, by omega⟩ * h ⟨k.val - a.val - b.val, by omega⟩)) =
      sumFinRat (fun a : Fin (k.val + 1) =>
        sumFinRat (fun s : Fin (k.val + 1) =>
          if ha : a.val ≤ s.val then
            f ⟨a.val, by omega⟩ * g ⟨s.val - a.val, by omega⟩ * h ⟨k.val - s.val, by omega⟩
          else 0)) := by
    apply sumFinRat_congr; intro a
    rw [← sumFinRat_mul_left]
    -- Reindex `s ∈ [a, k]` to `b = s - a ∈ [0, k - a]` via truncation on `b`
    have hbij : sumFinRat (fun s : Fin (k.val + 1) =>
        if ha : a.val ≤ s.val then
          f ⟨a.val, by omega⟩ * g ⟨s.val - a.val, by omega⟩ * h ⟨k.val - s.val, by omega⟩
        else 0) =
        sumFinRat (fun b : Fin (k.val + 1) =>
          if hb : b.val ≤ k.val - a.val then
            f ⟨a.val, by omega⟩ * g ⟨b.val, by omega⟩ * h ⟨k.val - a.val - b.val, by omega⟩
          else 0) := by
      -- Bijection `s ↦ (if a ≤ s then s - a else k - a + 1 + s)` on `Fin (k + 1)`
      let fwd : Fin (k.val + 1) → Fin (k.val + 1) := fun s =>
        if h : a.val ≤ s.val then ⟨s.val - a.val, by omega⟩
        else ⟨k.val - a.val + 1 + s.val, by omega⟩
      let bwd : Fin (k.val + 1) → Fin (k.val + 1) := fun b =>
        if h : b.val ≤ k.val - a.val then ⟨a.val + b.val, by omega⟩
        else ⟨b.val - (k.val - a.val + 1), by omega⟩
      apply sumFinRat_bij fwd bwd
      · intro s; unfold fwd bwd
        by_cases h : a.val ≤ s.val
        · simp only [h, dite_true]; have h2 : s.val - a.val ≤ k.val - a.val := by omega
          simp only [h2, dite_true]; apply Fin.ext; dsimp only; omega
        · simp only [h, dite_false]; have h2 : ¬(k.val - a.val + 1 + s.val ≤ k.val - a.val) := by omega
          simp only [h2, dite_false]; apply Fin.ext; dsimp only; omega
      · intro b; unfold fwd bwd
        by_cases h : b.val ≤ k.val - a.val
        · simp only [h, dite_true]; have h2 : a.val ≤ a.val + b.val := by omega
          simp only [h2, dite_true]; apply Fin.ext; dsimp only; omega
        · simp only [h, dite_false]; have h2 : ¬(a.val ≤ b.val - (k.val - a.val + 1)) := by omega
          simp only [h2, dite_false]; apply Fin.ext; dsimp only; omega
      · intro s; unfold fwd
        by_cases h : a.val ≤ s.val
        · have h2 : s.val - a.val ≤ k.val - a.val := by omega
          simp only [h, h2, dite_true]
          have hsub : k.val - a.val - (s.val - a.val) = k.val - s.val := by omega
          simp only [hsub]
        · have h2 : ¬(k.val - a.val + 1 + s.val ≤ k.val - a.val) := by omega
          simp only [h, h2, dite_false]
    rw [hbij]
    rw [sumFinRat_truncate (A := k.val - a.val + 1) (B := k.val + 1) (by omega)
      (fun b => if hb : b.val ≤ k.val - a.val then
          f ⟨a.val, by omega⟩ * g ⟨b.val, by omega⟩ * h ⟨k.val - a.val - b.val, by omega⟩
        else 0)
      (fun b hb => by rw [dif_neg (by omega)])]
    apply sumFinRat_congr; intro b
    have hle : b.val ≤ k.val - a.val := by omega
    simp only [hle, dite_true]; grind
  rw [hpadL, hpadR, sumFinRat_swap]

theorem pow_add {m : Nat} (f : FPS m) (a b : Nat) :
    pow f (a + b) = mul (pow f a) (pow f b) := by
  induction b with
  | zero => rw [Nat.add_zero, pow, mul_one]
  | succ b ih => rw [Nat.add_succ, pow, pow, ih, mul_assoc]

theorem neg_eq_smul {m : Nat} (f : FPS m) : neg f = smul (-1) f := by
  funext k; simp [neg, smul]; grind

theorem pow_smul {m : Nat} (c : Rat) (f : FPS m) (n : Nat) :
    pow (smul c f) n = smul (c ^ n) (pow f n) := by
  induction n with
  | zero => funext k; simp [pow, smul, one]
  | succ n ih =>
    rw [pow, pow, ih, smul_mul_left, smul_mul_right, Rat.pow_succ]
    funext k; simp [smul]; grind

theorem sub_eq_add_neg {m : Nat} (f g : FPS m) : sub f g = add f (neg g) := by
  funext k; simp [sub, add, neg]; grind

/-- Binomial expansion `(f - g)^b = ∑_{i=0}^b C(b, i) (-1)^(b - i) g^(b - i) f^i` in `FPS m`. -/
theorem pow_sub_binomial {m : Nat} (f g : FPS m) (b : Nat) :
    pow (sub f g) b = sumFin (fun i : Fin (b + 1) =>
      smul ((binomNat b i.val : Rat) * (-1 : Rat) ^ (b - i.val))
        (mul (pow g (b - i.val)) (pow f i.val))) := by
  induction b with
  | zero =>
    funext k; simp [pow, sumFin, sumList, List.finRange, binomNat, smul, mul_one]; grind
  | succ b ih =>
    rw [pow, ih, sub_eq_add_neg, mul_add]
    have h1 : mul (sumFin (fun i : Fin (b + 1) =>
        smul ((binomNat b i.val : Rat) * (-1 : Rat) ^ (b - i.val))
          (mul (pow g (b - i.val)) (pow f i.val)))) f =
        sumFin (fun i : Fin (b + 1) =>
          smul ((binomNat b i.val : Rat) * (-1 : Rat) ^ (b - i.val))
            (mul (pow g (b - i.val)) (pow f (i.val + 1)))) := by
      unfold sumFin; rw [mul_sumList_left]
      funext k; simp only [sumList]; apply sumListRat_map_congr; intro i _
      rw [smul_mul_left, mul_assoc]; rfl
    have h2 : mul (sumFin (fun i : Fin (b + 1) =>
        smul ((binomNat b i.val : Rat) * (-1 : Rat) ^ (b - i.val))
          (mul (pow g (b - i.val)) (pow f i.val)))) (neg g) =
        sumFin (fun i : Fin (b + 1) =>
          smul ((binomNat b i.val : Rat) * (-1 : Rat) ^ (b + 1 - i.val))
            (mul (pow g (b + 1 - i.val)) (pow f i.val))) := by
      unfold sumFin; rw [mul_sumList_left]
      funext k; simp only [sumList]; apply sumListRat_map_congr; intro i _
      rw [neg_eq_smul, smul_mul_left, smul_mul_right]
      have hsub : b + 1 - i.val = (b - i.val) + 1 := by omega
      have hcomm : mul (mul (pow g (b - i.val)) (pow f i.val)) g =
          mul (pow g (b + 1 - i.val)) (pow f i.val) := by
        rw [hsub, pow, mul_assoc, mul_comm (pow f i.val) g, ← mul_assoc]
      rw [hcomm, hsub, Rat.pow_succ]; simp [smul]; grind
    rw [h1, h2]
    funext k
    simp only [add, sumFin, sumList]
    change sumFinRat (fun i : Fin (b + 1) =>
        (smul ((binomNat b i.val : Rat) * (-1 : Rat) ^ (b - i.val)) (mul (pow g (b - i.val)) (pow f (i.val + 1)))) k) +
      sumFinRat (fun i : Fin (b + 1) =>
        (smul ((binomNat b i.val : Rat) * (-1 : Rat) ^ (b + 1 - i.val)) (mul (pow g (b + 1 - i.val)) (pow f i.val))) k) =
      sumFinRat (fun i : Fin (b + 2) =>
        (smul ((binomNat (b + 1) i.val : Rat) * (-1 : Rat) ^ (b + 1 - i.val)) (mul (pow g (b + 1 - i.val)) (pow f i.val))) k)
    conv => lhs; arg 1; rw [sumFinRat_succ_last]
    conv => lhs; arg 2; rw [sumFinRat_succ]
    conv => rhs; rw [sumFinRat_succ_last]; arg 1; rw [sumFinRat_succ]
    -- Combine middle `i ∈ Fin b` using Pascal's rule `binomNat (b + 1) (i + 1) = binomNat b i + binomNat b (i + 1)`
    have hmid : sumFinRat (fun i : Fin b =>
        (smul ((binomNat b i.val : Rat) * (-1 : Rat) ^ (b - i.val))
          (mul (pow g (b - i.val)) (pow f (i.val + 1)))) k) +
        sumFinRat (fun i : Fin b =>
        (smul ((binomNat b (i.val + 1) : Rat) * (-1 : Rat) ^ (b + 1 - (i.val + 1)))
          (mul (pow g (b + 1 - (i.val + 1))) (pow f (i.val + 1)))) k) =
        sumFinRat (fun i : Fin b =>
        (smul ((binomNat (b + 1) (i.val + 1) : Rat) * (-1 : Rat) ^ (b + 1 - (i.val + 1)))
          (mul (pow g (b + 1 - (i.val + 1))) (pow f (i.val + 1)))) k) := by
      rw [← sumFinRat_add]
      apply sumFinRat_congr; intro i
      have hsub : b + 1 - (i.val + 1) = b - i.val := by omega
      have hbin : (binomNat (b + 1) (i.val + 1) : Rat) =
          (binomNat b i.val : Rat) + (binomNat b (i.val + 1) : Rat) := by
        simp only [binomNat, Rat.natCast_add]
      simp only [hsub, hbin, smul]; grind
    have hlast : (smul ((binomNat b b : Rat) * (-1 : Rat) ^ (b - b))
        (mul (pow g (b - b)) (pow f (b + 1)))) k =
        (smul ((binomNat (b + 1) (b + 1) : Rat) * (-1 : Rat) ^ (b + 1 - (b + 1)))
          (mul (pow g (b + 1 - (b + 1))) (pow f (b + 1)))) k := by
      simp [binomNat_self]
    have hfirst : (smul ((binomNat b 0 : Rat) * (-1 : Rat) ^ (b + 1 - 0))
        (mul (pow g (b + 1 - 0)) (pow f 0))) k =
        (smul ((binomNat (b + 1) 0 : Rat) * (-1 : Rat) ^ (b + 1 - 0))
          (mul (pow g (b + 1 - 0)) (pow f 0))) k := by
      simp [binomNat]
    change (_ + (smul ((binomNat b b : Rat) * (-1 : Rat) ^ (b - b)) (mul (pow g (b - b)) (pow f (b + 1)))) k) +
      ((smul ((binomNat b 0 : Rat) * (-1 : Rat) ^ (b + 1 - 0)) (mul (pow g (b + 1 - 0)) (pow f 0))) k + _) =
      ((smul ((binomNat (b + 1) 0 : Rat) * (-1 : Rat) ^ (b + 1 - 0)) (mul (pow g (b + 1 - 0)) (pow f 0))) k + _) +
      (smul ((binomNat (b + 1) (b + 1) : Rat) * (-1 : Rat) ^ (b + 1 - (b + 1))) (mul (pow g (b + 1 - (b + 1))) (pow f (b + 1)))) k
    rw [hlast, hfirst]
    have hrearr : ∀ (x y z w : Rat), (x + y) + (z + w) = (z + (x + w)) + y := fun _ _ _ _ => by grind
    rw [hrearr]
    congr 1; congr 1

end FPS

/-- Binomial expansion `(s - x)^b = ∑_{i=0}^b C(b, i) (-1)^(b - i) x^(b - i) s^i` over `Rat`. -/
theorem rat_pow_sub_binomial (s x : Rat) (b : Nat) :
    (s - x) ^ b = sumFinRat (fun i : Fin (b + 1) =>
      (binomNat b i.val : Rat) * (-1 : Rat) ^ (b - i.val) * x ^ (b - i.val) * s ^ i.val) := by
  have h : s - x = s + (-x) := by grind
  rw [h, rat_pow_add s (-x) b]
  apply sumFinRat_congr; intro i
  have hneg : (-x) ^ (b - i.val) = (-1 : Rat) ^ (b - i.val) * x ^ (b - i.val) := by
    induction (b - i.val) with
    | zero => simp
    | succ k ih => rw [Rat.pow_succ, Rat.pow_succ, ih]; grind
  rw [hneg]; grind

/-- Binomial expansion `(C s - X)^b = ∑_{i=0}^b C(C(b, i) (-1)^(b-i) s^i) * X^(b-i)` in `RatPoly`. -/
theorem ratPoly_pow_sub_binomial (s : Rat) (b : Nat) :
    (RatPoly.C s - RatPoly.X) ^ b =
    polyTrunc (b + 1) (fun k =>
      if k ≤ b then (binomNat b (b - k) : Rat) * (-1 : Rat) ^ k * s ^ (b - k) else 0) := by
  apply poly_eq_of_eval_eq; intro x
  rw [RatPoly.eval_pow, RatPoly.eval_sub, RatPoly.eval_C, RatPoly.eval_X, rat_pow_sub_binomial s x b]
  have h1 : (polyTrunc (b + 1) (fun k =>
      if k ≤ b then (binomNat b (b - k) : Rat) * (-1 : Rat) ^ k * s ^ (b - k) else 0)).eval x =
      sumFinRat (fun k : Fin (b + 1) =>
        (binomNat b (b - k.val) : Rat) * (-1 : Rat) ^ k.val * s ^ (b - k.val) * x ^ k.val) := by
    unfold RatPoly.eval
    rw [← sumFinRat_truncate (polyTrunc_len_le _ _)
      (fun k : Fin (b + 1) => (polyTrunc (b + 1) (fun k =>
        if k ≤ b then (binomNat b (b - k) : Rat) * (-1 : Rat) ^ k * s ^ (b - k) else 0)).coeff k.val * x ^ k.val)
      (fun k hk => by rw [(polyTrunc _ _).zero_above k.val hk]; simp)]
    apply sumFinRat_congr; intro k
    rw [polyTrunc_coeff, if_pos k.isLt, if_pos (by omega)]
  rw [h1]
  apply sumFinRat_bij (fun i => ⟨b - i.val, by omega⟩) (fun k => ⟨b - k.val, by omega⟩)
    (fun i => Fin.ext (by simp; omega)) (fun k => Fin.ext (by simp; omega))
  intro i
  have hsub : b - (b - i.val) = i.val := by omega
  simp only [hsub]; grind

/-! ### Part 1: The Two-Part Polynomial `H_d` and the Fischer Norm Identity -/

namespace IntLattice

variable {n : Nat} (L : IntLattice n)

/-- Half-difference squared `(x - y)^2 / 4` as a `Nat`, for `x, y ∈ X_d`. -/
def halfDiffNorm (x y : IntVec n) : Nat :=
  (L.normI (subInt x y) / 4).toNat

/-- Half-sum squared `(x + y)^2 / 4` as a `Nat`, for `x, y ∈ X_d`. -/
def halfSumNorm (x y : IntVec n) : Nat :=
  (L.normI (addInt x y) / 4).toNat

theorem halfDiff_add_halfSum {d x y : IntVec n}
    (hx : x ∈ L.shortestLifts d) (hy : y ∈ L.shortestLifts d) :
    L.halfDiffNorm x y + L.halfSumNorm x y = L.normNat d ∧
    (L.halfSumNorm x y : Int) - (L.halfDiffNorm x y : Int) = L.dotI x y ∧
    (-1 : Rat) ^ (L.halfDiffNorm x y) = L.ordinarySign d x * L.ordinarySign d y := by
  obtain ⟨⟨px, rfl⟩, hnx⟩ := L.mem_shortestLifts.mp hx
  obtain ⟨⟨py, rfl⟩, hny⟩ := L.mem_shortestLifts.mp hy
  have hsub : subInt (subInt d (smulInt 2 px)) (subInt d (smulInt 2 py)) = smulInt 2 (subInt py px) := by
    funext i; simp [subInt, smulInt]; omega
  have hadd : addInt (subInt d (smulInt 2 px)) (subInt d (smulInt 2 py)) = smulInt 2 (subInt d (addInt px py)) := by
    funext i; simp [addInt, subInt, smulInt]; omega
  have hdn : (L.halfDiffNorm (subInt d (smulInt 2 px)) (subInt d (smulInt 2 py)) : Int) =
      L.normI (subInt py px) := by
    unfold halfDiffNorm; rw [hsub, L.normI_smul]
    have hnn := L.normI_nonneg (subInt py px)
    have hdiv : (2 * 2 * L.normI (subInt py px)) / 4 = L.normI (subInt py px) := by omega
    rw [hdiv]; omega
  have hsn : (L.halfSumNorm (subInt d (smulInt 2 px)) (subInt d (smulInt 2 py)) : Int) =
      L.normI (subInt d (addInt px py)) := by
    unfold halfSumNorm; rw [hadd, L.normI_smul]
    have hnn := L.normI_nonneg (subInt d (addInt px py))
    have hdiv : (2 * 2 * L.normI (subInt d (addInt px py))) / 4 = L.normI (subInt d (addInt px py)) := by omega
    rw [hdiv]; omega
  have hpara_sum : 4 * (L.normI (subInt py px) + L.normI (subInt d (addInt px py))) =
      2 * L.normI (subInt d (smulInt 2 px)) + 2 * L.normI (subInt d (smulInt 2 py)) := by
    have h1 := L.normI_sub (subInt d (smulInt 2 px)) (subInt d (smulInt 2 py))
    have h2 := L.normI_add (subInt d (smulInt 2 px)) (subInt d (smulInt 2 py))
    rw [hsub, L.normI_smul] at h1
    rw [hadd, L.normI_smul] at h2
    omega
  have hpara_diff : 4 * (L.normI (subInt d (addInt px py)) - L.normI (subInt py px)) =
      4 * L.dotI (subInt d (smulInt 2 px)) (subInt d (smulInt 2 py)) := by
    have h1 := L.normI_sub (subInt d (smulInt 2 px)) (subInt d (smulInt 2 py))
    have h2 := L.normI_add (subInt d (smulInt 2 px)) (subInt d (smulInt 2 py))
    rw [hsub, L.normI_smul] at h1
    rw [hadd, L.normI_smul] at h2
    omega
  have hnd := L.normNat_cast d
  refine ⟨by omega, by omega, ?_⟩
  rw [L.ordinarySign_part, L.ordinarySign_part, ← rat_pow_add_exp]
  have hpar : L.halfDiffNorm (subInt d (smulInt 2 px)) (subInt d (smulInt 2 py)) % 2 =
      (L.normNat px + L.normNat py) % 2 := by
    have h1 := L.normI_sub py px
    have h2 := L.normNat_cast px
    have h3 := L.normNat_cast py
    omega
  have hpow_mod : ∀ t : Nat, (-1 : Rat) ^ t = if t % 2 = 0 then 1 else -1 := by
    intro t; induction t with
    | zero => simp
    | succ t iht =>
      rw [Rat.pow_succ, iht]
      by_cases h2 : t % 2 = 0
      · have h2' : (t + 1) % 2 ≠ 0 := by omega
        rw [if_pos h2, if_neg h2']; grind
      · have h2' : (t + 1) % 2 = 0 := by omega
        rw [if_neg h2, if_pos h2']; grind
  rw [hpow_mod, hpow_mod, hpar]

/-- Explicit coefficient `h_i` in `H_d(X, S - X) = ∑_{i=0}^A h_i X^{A - i} S^i`. -/
noncomputable def H_coeff (d : IntVec n) (i : Nat) : Rat :=
  sumListRat ((L.shortestLifts d).map fun x =>
    sumListRat ((L.shortestLifts d).map fun y =>
      let b := L.halfSumNorm x y
      if i ≤ b then (binomNat b i : Rat) * (-1 : Rat) ^ (b - i) else 0))

/-- Two-part counting function `H_d(u, v) = ∑_{x, y ∈ X_d} u^{(x-y)^2/4} v^{(x+y)^2/4}`. -/
noncomputable def H_eval (d : IntVec n) (u v : Rat) : Rat :=
  sumListRat ((L.shortestLifts d).map fun x =>
    sumListRat ((L.shortestLifts d).map fun y =>
      u ^ (L.halfDiffNorm x y) * v ^ (L.halfSumNorm x y)))

theorem H_eval_symm (d : IntVec n) (u v : Rat) : L.H_eval d u v = L.H_eval d v u := by
  unfold H_eval
  -- Bijection `(x, y) ↦ (x, -y)` swaps `halfDiffNorm` and `halfSumNorm`.
  apply sumListRat_map_congr; intro x _
  apply sumListRat_map_bij (L.shortestLifts d) (L.shortestLifts d)
    (L.shortestLifts_nodup d) (L.shortestLifts_nodup d)
    negInt negInt
    (fun y hy => by
      obtain ⟨hs, hn⟩ := L.mem_shortestLifts.mp hy
      exact L.mem_shortestLifts.mpr ⟨SameMod2.neg hs, by rw [L.normI_neg]; exact hn⟩)
    (fun y hy => by
      obtain ⟨hs, hn⟩ := L.mem_shortestLifts.mp hy
      exact L.mem_shortestLifts.mpr ⟨SameMod2.neg hs, by rw [L.normI_neg]; exact hn⟩)
    (fun y _ => by funext i; simp [negInt])
    (fun y _ => by funext i; simp [negInt])
  intro y _
  have h1 : subInt x (negInt y) = addInt x y := by funext i; simp [subInt, negInt, addInt]
  have h2 : addInt x (negInt y) = subInt x y := by funext i; simp [subInt, negInt, addInt]; omega
  unfold halfDiffNorm halfSumNorm; rw [h1, h2]; grind

theorem H_eval_expand (d : IntVec n) (x s : Rat) :
    L.H_eval d x (s - x) =
    sumFinRat (fun i : Fin (L.normNat d + 1) =>
      L.H_coeff d i.val * x ^ (L.normNat d - i.val) * s ^ i.val) := by
  let A := L.normNat d
  unfold H_eval H_coeff
  have hterm : ∀ u ∈ L.shortestLifts d, ∀ v ∈ L.shortestLifts d,
      x ^ (L.halfDiffNorm u v) * (s - x) ^ (L.halfSumNorm u v) =
      sumFinRat (fun i : Fin (A + 1) =>
        (if i.val ≤ L.halfSumNorm u v then
          (binomNat (L.halfSumNorm u v) i.val : Rat) * (-1 : Rat) ^ (L.halfSumNorm u v - i.val)
        else 0) * x ^ (A - i.val) * s ^ i.val) := by
    intro u hu v hv
    have hab := (L.halfDiff_add_halfSum hu hv).1
    rw [rat_pow_sub_binomial s x (L.halfSumNorm u v), ← sumFinRat_mul_left]
    rw [sumFinRat_truncate (A := L.halfSumNorm u v + 1) (B := A + 1) (by omega)
      (fun i => (if i.val ≤ L.halfSumNorm u v then
          (binomNat (L.halfSumNorm u v) i.val : Rat) * (-1 : Rat) ^ (L.halfSumNorm u v - i.val)
        else 0) * x ^ (A - i.val) * s ^ i.val)
      (fun i hi => by rw [if_neg (by omega)]; grind)]
    apply sumFinRat_congr; intro i
    have hle : i.val ≤ L.halfSumNorm u v := by omega
    rw [if_pos hle]
    have hexp : L.halfDiffNorm u v + (L.halfSumNorm u v - i.val) = A - i.val := by omega
    rw [← hexp, rat_pow_add_exp]; grind
  rw [sumListRat_map_congr _ (fun u hu => sumListRat_map_congr _ (fun v hv => hterm u hu v hv))]
  unfold sumFinRat
  rw [sumListRat_map_congr _ (fun u _ => sumListRat_map_swap _ _ _)]
  rw [sumListRat_map_swap]
  apply sumListRat_map_congr; intro i _
  rw [← sumListRat_map_mul_right, ← sumListRat_map_mul_right]
  apply sumListRat_map_congr; intro u _
  rw [← sumListRat_map_mul_right, ← sumListRat_map_mul_right]

/-- Fischer norm identity in `FPS`: `H_coeff d i = 0` for `i < σ(d)` and `0 < H_coeff d (σ(d))`. -/
theorem H_coeff_spec {d : IntVec n} (hd : L.IsShortest d) :
    (∀ i < L.sigma d, L.H_coeff d i = 0) ∧ 0 < L.H_coeff d (L.sigma d) := by
  let A := L.normNat d
  let m := A + 2
  have hm0 : 0 < m := by omega
  have hm1 : 1 < m := by omega
  -- Define `H_FPS = ∑_{x,y ∈ X_d} (-expFPS (-1))^{a(x,y)} * (expFPS 1)^{b(x,y)}` in `FPS m`.
  let Xf : FPS m := FPS.neg (FPS.expFPS m (-1))
  let Yf : FPS m := FPS.expFPS m 1
  let Sf : FPS m := FPS.add Xf Yf
  have hYf_eq : Yf = FPS.sub Sf Xf := by
    funext k; simp [Sf, FPS.add, FPS.sub]; grind
  let H_fps : FPS m := FPS.sumList (L.shortestLifts d) fun x =>
    FPS.sumList (L.shortestLifts d) fun y =>
      FPS.mul (FPS.pow Xf (L.halfDiffNorm x y)) (FPS.pow Yf (L.halfSumNorm x y))
  -- Identity 1: `H_fps = ∑_{i=0}^A H_coeff d i • (Xf^{A-i} * Sf^i)`.
  have hH_expand : H_fps = FPS.sumFin (fun i : Fin (A + 1) =>
      FPS.smul (L.H_coeff d i.val) (FPS.mul (FPS.pow Xf (A - i.val)) (FPS.pow Sf i.val))) := by
    funext k
    simp only [H_fps, FPS.sumFin, FPS.sumList]
    have hterm : ∀ x ∈ L.shortestLifts d, ∀ y ∈ L.shortestLifts d,
        (FPS.mul (FPS.pow Xf (L.halfDiffNorm x y)) (FPS.pow Yf (L.halfSumNorm x y))) k =
        sumFinRat (fun i : Fin (A + 1) =>
          (if i.val ≤ L.halfSumNorm x y then
            (binomNat (L.halfSumNorm x y) i.val : Rat) * (-1 : Rat) ^ (L.halfSumNorm x y - i.val)
          else 0) * (FPS.mul (FPS.pow Xf (A - i.val)) (FPS.pow Sf i.val)) k) := by
      intro x hx y hy
      have hab := (L.halfDiff_add_halfSum hx hy).1
      rw [hYf_eq, FPS.pow_sub_binomial Sf Xf (L.halfSumNorm x y)]
      unfold FPS.sumFin
      rw [FPS.mul_sumList_right]
      simp only [FPS.sumList]
      change sumFinRat _ = _
      rw [sumFinRat_truncate (A := L.halfSumNorm x y + 1) (B := A + 1) (by omega)
        (fun i => (if i.val ≤ L.halfSumNorm x y then
            (binomNat (L.halfSumNorm x y) i.val : Rat) * (-1 : Rat) ^ (L.halfSumNorm x y - i.val)
          else 0) * (FPS.mul (FPS.pow Xf (A - i.val)) (FPS.pow Sf i.val)) k)
        (fun i hi => by rw [if_neg (by omega)]; grind)]
      apply sumFinRat_congr; intro i
      have hle : i.val ≤ L.halfSumNorm x y := by omega
      rw [if_pos hle, FPS.smul_mul_right, ← FPS.mul_assoc, ← FPS.pow_add]
      have hexp : L.halfDiffNorm x y + (L.halfSumNorm x y - i.val) = A - i.val := by omega
      rw [hexp]; rfl
    rw [sumListRat_map_congr _ (fun x hx => sumListRat_map_congr _ (fun y hy => hterm x hx y hy))]
    unfold sumFinRat
    rw [sumListRat_map_congr _ (fun x _ => sumListRat_map_swap _ _ _)]
    rw [sumListRat_map_swap]
    apply sumListRat_map_congr; intro i _
    unfold H_coeff FPS.smul
    rw [← sumListRat_map_mul_right]
    apply sumListRat_map_congr; intro x _
    rw [← sumListRat_map_mul_right]
  -- Identity 2: `H_fps ⟨j, hj⟩ = (1 / j!) * ∑_{x,y ∈ X_d} ε(x) ε(y) (x · y)^j`.
  have hH_fischer : ∀ (j : Nat) (hj : j < m),
      H_fps ⟨j, hj⟩ =
      (factNat j : Rat)⁻¹ * sumListRat ((L.shortestLifts d).map fun x =>
        sumListRat ((L.shortestLifts d).map fun y =>
          L.ordinarySign d x * L.ordinarySign d y * (L.dotQ (ofInt x) (ofInt y)) ^ j)) := by
    intro j hj
    simp only [H_fps, FPS.sumList]
    rw [← sumListRat_map_mul_left]
    apply sumListRat_map_congr; intro x hx
    rw [← sumListRat_map_mul_left]
    apply sumListRat_map_congr; intro y hy
    obtain ⟨_, hdiff, hsign⟩ := L.halfDiff_add_halfSum hx hy
    have hmul_fps := FPS.neg_pow_mul_expFPS m (L.halfDiffNorm x y) (L.halfSumNorm x y)
    have hpt := congrFun hmul_fps ⟨j, hj⟩
    change (FPS.mul (FPS.pow Xf (L.halfDiffNorm x y)) (FPS.pow Yf (L.halfSumNorm x y))) ⟨j, hj⟩ = _
    rw [hpt]
    simp only [FPS.smul, FPS.expFPS, hsign]
    have hdot_eq : (L.halfSumNorm x y : Rat) - (L.halfDiffNorm x y : Rat) = L.dotQ (ofInt x) (ofInt y) := by
      rw [L.dotQ_ofInt, ← hdiff, Rat.intCast_sub]; rfl
    rw [hdot_eq, Rat.div_def]; grind
  -- Diagonalize `L.bilin` to show `∑_{x,y} ε(x) ε(y) (x · y)^j` is `0` for `j < σ(d)` and `> 0` for `j = σ(d)`.
  obtain ⟨e, he_pos, he_orth, he_span⟩ := exists_full_orth_basis L.bilin
  have hdiag : ∀ (x y : RatVec n), L.dotQ x y =
      sumFinRat fun r : Fin n => (L.bilin.qform (e r))⁻¹ * (L.dotQ x (e r) * L.dotQ y (e r)) := by
    intro x y
    change L.bilin.dot x y = _
    rw [bilinear_diag_expand L.bilin e he_pos he_span x y]
    apply sumFinRat_congr; intro r
    have hne : L.bilin.qform (e r) ≠ 0 := by have := he_pos r; grind
    rw [Rat.div_def, Rat.div_def]
    have hcancel : L.bilin.qform (e r) * (L.bilin.qform (e r))⁻¹ = 1 := Rat.mul_inv_cancel _ hne
    calc
      L.bilin.qform (e r) * (L.bilin.dot x (e r) * (L.bilin.qform (e r))⁻¹) *
        (L.bilin.dot y (e r) * (L.bilin.qform (e r))⁻¹)
        = (L.bilin.qform (e r) * (L.bilin.qform (e r))⁻¹) *
          ((L.bilin.qform (e r))⁻¹ * (L.bilin.dot x (e r) * L.bilin.dot y (e r))) := by grind
      _ = _ := by rw [hcancel, Rat.one_mul]
  -- For any `j`, expand `(L.dotQ x y)^j` over `α : Fin j → Fin n`.
  have hallIdx_pow : ∀ (j : Nat) (f : Fin n → Rat),
      (sumFinRat f) ^ j = sumListRat ((allIdx n j).map fun α => finProdRat fun r => f (α r)) := by
    intro j f; induction j with
    | zero =>
      simp [allIdx, finProdRat, List.finRange]; grind
    | succ j ih =>
      rw [Rat.pow_succ, ih]
      have hcomm : sumListRat ((allIdx n j).map fun α => finProdRat fun r => f (α r)) * sumFinRat f =
          sumFinRat (fun a : Fin n => f a * sumListRat ((allIdx n j).map fun α => finProdRat fun r => f (α r))) := by
        rw [Rat.mul_comm, ← sumFinRat_mul_right]
      rw [hcomm]
      have hflat : ∀ (l : List (Fin n)),
          sumListRat (l.map fun a => f a * sumListRat ((allIdx n j).map fun α => finProdRat fun r => f (α r))) =
          sumListRat ((l.flatMap fun a => (allIdx n j).map fun α => Fin.cases (motive := fun _ => Fin n) a α).map
            fun β => finProdRat fun r => f (β r)) := by
        intro l; induction l with
        | nil => simp
        | cons a l ihl =>
          simp only [List.map_cons, sumListRat_cons, List.flatMap_cons, List.map_append,
            sumListRat_append, ihl]
          congr 1
          rw [← sumListRat_map_mul_left, List.map_map]
          apply sumListRat_map_congr; intro α _
          simp only [Function.comp, finProdRat, List.finRange_succ, List.map_cons, List.foldr_cons,
            List.map_map, Fin.cases_zero]; rfl
      exact hflat (List.finRange n)
  have hsum_sq : ∀ (j : Nat),
      sumListRat ((L.shortestLifts d).map fun x =>
        sumListRat ((L.shortestLifts d).map fun y =>
          L.ordinarySign d x * L.ordinarySign d y * (L.dotQ (ofInt x) (ofInt y)) ^ j)) =
      sumListRat ((allIdx n j).map fun α =>
        (finProdRat fun r => (L.bilin.qform (e (α r)))⁻¹) *
        (sumListRat ((L.shortestLifts d).map fun x =>
          L.ordinarySign d x * finProdRat fun r => L.dotQ (ofInt x) (e (α r)))) ^ 2) := by
    intro j
    have hinner : ∀ x y : IntVec n,
        L.ordinarySign d x * L.ordinarySign d y * (L.dotQ (ofInt x) (ofInt y)) ^ j =
        sumListRat ((allIdx n j).map fun α =>
          (finProdRat fun r => (L.bilin.qform (e (α r)))⁻¹) *
          (L.ordinarySign d x * finProdRat fun r => L.dotQ (ofInt x) (e (α r))) *
          (L.ordinarySign d y * finProdRat fun r => L.dotQ (ofInt y) (e (α r)))) := by
      intro x y
      rw [hdiag (ofInt x) (ofInt y), hallIdx_pow j]
      rw [← sumListRat_map_mul_left]
      apply sumListRat_map_congr; intro α _
      have hprod_split : ∀ (k : Nat) (a b c : Fin k → Rat),
          finProdRat (fun r => a r * (b r * c r)) = finProdRat a * (finProdRat b * finProdRat c) := by
        intro k a b c
        have go : ∀ l : List (Fin k),
            (l.map fun r => a r * (b r * c r)).foldr (· * ·) 1 =
            (l.map a).foldr (· * ·) 1 * ((l.map b).foldr (· * ·) 1 * (l.map c).foldr (· * ·) 1) := by
          intro l; induction l with
          | nil => simp
          | cons r l ihl => simp only [List.map_cons, List.foldr_cons, ihl]; grind
        exact go (List.finRange k)
      rw [hprod_split]; grind
    rw [sumListRat_map_congr _ (fun x _ => sumListRat_map_congr _ (fun y _ => hinner x y))]
    rw [sumListRat_map_congr _ (fun x _ => sumListRat_map_swap _ _ _)]
    rw [sumListRat_map_swap]
    apply sumListRat_map_congr; intro α _
    have hfactor : sumListRat ((L.shortestLifts d).map fun x =>
        sumListRat ((L.shortestLifts d).map fun y =>
          (finProdRat fun r => (L.bilin.qform (e (α r)))⁻¹) *
          (L.ordinarySign d x * finProdRat fun r => L.dotQ (ofInt x) (e (α r))) *
          (L.ordinarySign d y * finProdRat fun r => L.dotQ (ofInt y) (e (α r))))) =
        (finProdRat fun r => (L.bilin.qform (e (α r)))⁻¹) *
        (sumListRat ((L.shortestLifts d).map fun x =>
          L.ordinarySign d x * finProdRat fun r => L.dotQ (ofInt x) (e (α r)))) *
        (sumListRat ((L.shortestLifts d).map fun y =>
          L.ordinarySign d y * finProdRat fun r => L.dotQ (ofInt y) (e (α r)))) := by
      have hfactor_inner : ∀ x : IntVec n,
          sumListRat ((L.shortestLifts d).map fun y =>
            (finProdRat fun r => (L.bilin.qform (e (α r)))⁻¹) *
            (L.ordinarySign d x * finProdRat fun r => L.dotQ (ofInt x) (e (α r))) *
            (L.ordinarySign d y * finProdRat fun r => L.dotQ (ofInt y) (e (α r)))) =
          ((finProdRat fun r => (L.bilin.qform (e (α r)))⁻¹) *
           (L.ordinarySign d x * finProdRat fun r => L.dotQ (ofInt x) (e (α r)))) *
          sumListRat ((L.shortestLifts d).map fun y =>
            L.ordinarySign d y * finProdRat fun r => L.dotQ (ofInt y) (e (α r))) := fun x =>
        sumListRat_map_mul_left _ _ _
      rw [sumListRat_map_congr _ (fun x _ => hfactor_inner x), sumListRat_map_mul_right, sumListRat_map_mul_left]
    rw [hfactor]; simp [Rat.pow_succ, Rat.pow_zero]; grind
  -- `PolyFun` helper for `finProdRat (fun r => L.dotQ x (e (α r)))`
  have hpoly_prod : ∀ (j : Nat) (α : Fin j → Fin n),
      PolyFun n j (fun x => finProdRat fun r => L.dotQ x (e (α r))) := by
    intro j α
    have h := PolyFun.listProd (List.finRange j) (fun r x => L.dotQ x (e (α r)))
      (fun r _ => PolyFun.dot_form L.bilin (e (α r)))
    rw [List.length_finRange] at h
    have heq : (fun x => (List.finRange j).foldr (fun r acc => L.dotQ x (e (α r)) * acc) 1) =
        (fun x => finProdRat fun r => L.dotQ x (e (α r))) := by
      funext x; unfold finProdRat
      have go : ∀ l : List (Fin j), l.foldr (fun r acc => L.dotQ x (e (α r)) * acc) 1 =
          (l.map fun r => L.dotQ x (e (α r))).foldr (· * ·) 1 := by
        intro l; induction l with
        | nil => rfl
        | cons a l ih => simp [ih]
      exact go (List.finRange j)
    rw [← heq]; exact h
  -- Hence `H_fps ⟨j, hj⟩ = 0` for `j < σ(d)` and `0 < H_fps ⟨σ(d), _⟩`.
  have hfps_zero : ∀ (j : Nat) (hj : j < m), j < L.sigma d → H_fps ⟨j, hj⟩ = 0 := by
    intro j hj hlt
    rw [hH_fischer j hj, hsum_sq j]
    have h0 : sumListRat ((allIdx n j).map fun α =>
        (finProdRat fun r => (L.bilin.qform (e (α r)))⁻¹) *
        (sumListRat ((L.shortestLifts d).map fun x =>
          L.ordinarySign d x * finProdRat fun r => L.dotQ (ofInt x) (e (α r)))) ^ 2) = 0 := by
      apply sumListRat_map_zero; intro α _
      have hv := L.twistedOrder_vanishes hd (SignChar.trivial n) hlt (hpoly_prod j α)
      have htr : sumListRat ((L.shortestLifts d).map fun x =>
          L.ordinarySign d x * finProdRat fun r => L.dotQ (ofInt x) (e (α r))) =
          sumListRat ((L.shortestLifts d).map fun x =>
            L.twistedSign (SignChar.trivial n) d x * finProdRat fun r => L.dotQ (ofInt x) (e (α r))) := by
        apply sumListRat_map_congr; intro x _; simp [twistedSign, SignChar.trivial]
      rw [htr, hv]; grind
    rw [h0]; grind
  have hσ_le : L.sigma d ≤ A := L.twistedOrder_le_norm hd (SignChar.trivial n)
  have hfps_pos : 0 < H_fps ⟨L.sigma d, by omega⟩ := by
    rw [hH_fischer (L.sigma d) (by omega), hsum_sq (L.sigma d)]
    have hfact_pos : (0 : Rat) < (factNat (L.sigma d) : Rat)⁻¹ := by
      have hp := rat_natCast_pos (factNat_pos (L.sigma d))
      have hne : (factNat (L.sigma d) : Rat) ≠ 0 := by grind
      have hmul : (factNat (L.sigma d) : Rat) * (factNat (L.sigma d) : Rat)⁻¹ = 1 := Rat.mul_inv_cancel _ hne
      by_cases h : (0 : Rat) < (factNat (L.sigma d) : Rat)⁻¹
      · exact h
      · exfalso
        have : (factNat (L.sigma d) : Rat) * (factNat (L.sigma d) : Rat)⁻¹ ≤ 0 := by
          have := Rat.mul_nonneg (Rat.le_of_lt hp) (show 0 ≤ -((factNat (L.sigma d) : Rat)⁻¹) by grind)
          grind
        grind
    -- Show every weight `∏ qform(e(α r))⁻¹ > 0`
    have hw_pos : ∀ α : Fin (L.sigma d) → Fin n,
        0 < finProdRat fun r => (L.bilin.qform (e (α r)))⁻¹ := by
      intro α
      have go : ∀ l : List (Fin (L.sigma d)),
          0 < (l.map fun r => (L.bilin.qform (e (α r)))⁻¹).foldr (· * ·) 1 := by
        intro l; induction l with
        | nil => simp; decide
        | cons r l ih =>
          simp only [List.map_cons, List.foldr_cons]
          have hq := he_pos (α r)
          have hqi : 0 < (L.bilin.qform (e (α r)))⁻¹ := by
            have hne : L.bilin.qform (e (α r)) ≠ 0 := by grind
            have hmul := Rat.mul_inv_cancel _ hne
            by_cases h : (0 : Rat) < (L.bilin.qform (e (α r)))⁻¹
            · exact h
            · exfalso
              have := Rat.mul_nonneg (Rat.le_of_lt hq) (show 0 ≤ -((L.bilin.qform (e (α r)))⁻¹) by grind)
              grind
          exact Rat.mul_pos hqi ih
      exact go (List.finRange _)
    -- Show at least one `α ∈ allIdx n (L.sigma d)` has nonzero moment.
    have hex_ne : ∃ α ∈ allIdx n (L.sigma d),
        sumListRat ((L.shortestLifts d).map fun x =>
          L.ordinarySign d x * finProdRat fun r => L.dotQ (ofInt x) (e (α r))) ≠ 0 := by
      apply Classical.byContradiction; intro hall
      -- If every `α` has moment 0, then every directional power `(x · z)^{σ(d)}` has moment 0.
      have hpow0 : ∀ k < L.sigma d + 1, ∀ z : RatVec n,
          sumListRat (((L.shortestLifts d).map ofInt).map fun x =>
            L.ordinarySign d (fun i => (x i).num) * (L.dotQ x z) ^ k) = 0 := by
        intro k hk z
        rw [List.map_map]
        have hcongr : sumListRat ((L.shortestLifts d).map
            ((fun x => L.ordinarySign d (fun i => (x i).num) * (L.dotQ x z) ^ k) ∘ ofInt)) =
            sumListRat ((L.shortestLifts d).map fun x =>
              L.ordinarySign d x * (L.dotQ (ofInt x) z) ^ k) := by
          apply sumListRat_map_congr; intro x _
          have hnum : (fun i => ((ofInt x) i).num) = x := funext fun _ => rfl
          simp only [Function.comp, hnum]
        rw [hcongr]
        by_cases hlt : k < L.sigma d
        · have hv := L.twistedOrder_vanishes hd (SignChar.trivial n) hlt
            (by have := PolyFun.pow (PolyFun.dot_form L.bilin z) k; rw [Nat.mul_one] at this; exact this)
          rw [← hv]; apply sumListRat_map_congr; intro x _; simp [twistedSign, SignChar.trivial]
        · have hkeq : k = L.sigma d := by omega
          subst hkeq
          have hexp : ∀ x : IntVec n, L.ordinarySign d x * (L.dotQ (ofInt x) z) ^ L.sigma d =
              sumListRat ((allIdx n (L.sigma d)).map fun α =>
                (finProdRat fun r => (L.bilin.qform (e (α r)))⁻¹ * L.dotQ z (e (α r))) *
                (L.ordinarySign d x * finProdRat fun r => L.dotQ (ofInt x) (e (α r)))) := by
            intro x
            rw [hdiag (ofInt x) z, hallIdx_pow (L.sigma d), ← sumListRat_map_mul_left]
            apply sumListRat_map_congr; intro α _
            have hsplit : ∀ (t : Nat) (a b c : Fin t → Rat),
                finProdRat (fun r => a r * (b r * c r)) =
                finProdRat (fun r => a r * c r) * finProdRat b := by
              intro t a b c
              have go : ∀ l : List (Fin t),
                  (l.map fun r => a r * (b r * c r)).foldr (· * ·) 1 =
                  (l.map fun r => a r * c r).foldr (· * ·) 1 * (l.map b).foldr (· * ·) 1 := by
                intro l; induction l with
                | nil => simp
                | cons r l ihl => simp only [List.map_cons, List.foldr_cons, ihl]; grind
              exact go (List.finRange t)
            rw [hsplit]; grind
          rw [sumListRat_map_congr _ (fun x _ => hexp x), sumListRat_map_swap]
          apply sumListRat_map_zero; intro α hα
          rw [sumListRat_map_mul_left]
          have h0 : sumListRat ((L.shortestLifts d).map fun x =>
              L.ordinarySign d x * finProdRat fun r => L.dotQ (ofInt x) (e (α r))) = 0 :=
            Classical.byContradiction fun hne => hall ⟨α, hα, hne⟩
          rw [h0]; grind
      have hv := (vanishesUpTo_iff_pow_dot L.bilin _ _ (L.sigma d + 1)).mpr hpow0
      obtain ⟨f, hf, hfw⟩ := L.exists_twistedOrder_witness hd (SignChar.trivial n)
      have h0 := hv (L.sigma d) (Nat.lt_succ_self _) f hf
      rw [List.map_map] at h0
      apply hfw; rw [← h0]; apply sumListRat_map_congr; intro x _
      have hnum : (fun i => ((ofInt x) i).num) = x := funext fun _ => rfl
      simp only [Function.comp, hnum, twistedSign, SignChar.trivial]; grind
    obtain ⟨α₀, hα₀, hne₀⟩ := hex_ne
    have hsum_pos : 0 < sumListRat ((allIdx n (L.sigma d)).map fun α =>
        (finProdRat fun r => (L.bilin.qform (e (α r)))⁻¹) *
        (sumListRat ((L.shortestLifts d).map fun x =>
          L.ordinarySign d x * finProdRat fun r => L.dotQ (ofInt x) (e (α r)))) ^ 2) := by
      let g := fun α : Fin (L.sigma d) → Fin n =>
        (finProdRat fun r => (L.bilin.qform (e (α r)))⁻¹) *
        (sumListRat ((L.shortestLifts d).map fun x =>
          L.ordinarySign d x * finProdRat fun r => L.dotQ (ofInt x) (e (α r)))) ^ 2
      have hnn : ∀ α, 0 ≤ g α := fun α => by
        dsimp only [g]
        have hsq : 0 ≤ (sumListRat ((L.shortestLifts d).map fun x =>
            L.ordinarySign d x * finProdRat fun r => L.dotQ (ofInt x) (e (α r)))) ^ 2 := by
          simp only [Rat.pow_succ, Rat.pow_zero, Rat.one_mul]; exact rat_sq_nonneg _
        exact Rat.mul_nonneg (Rat.le_of_lt (hw_pos α)) hsq
      have hpos₀ : 0 < g α₀ := by
        dsimp only [g]
        have hsq : 0 < (sumListRat ((L.shortestLifts d).map fun x =>
            L.ordinarySign d x * finProdRat fun r => L.dotQ (ofInt x) (e (α₀ r)))) ^ 2 := by
          simp only [Rat.pow_succ, Rat.pow_zero, Rat.one_mul]; exact rat_sq_pos hne₀
        exact Rat.mul_pos (hw_pos α₀) hsq
      have go : ∀ l : List (Fin (L.sigma d) → Fin n), α₀ ∈ l → 0 < sumListRat (l.map g) := by
        intro l hl; induction l with
        | nil => cases hl
        | cons a l ih =>
          simp only [List.map_cons, sumListRat_cons]
          rcases List.mem_cons.mp hl with rfl | hl'
          · have hrest : 0 ≤ sumListRat (l.map g) := by
              have go2 : ∀ l' : List (Fin (L.sigma d) → Fin n), 0 ≤ sumListRat (l'.map g) := by
                intro l'; induction l' with
                | nil => simp
                | cons b l' ihl' => simp only [List.map_cons, sumListRat_cons]; have := hnn b; grind
              exact go2 l
            grind
          · have := hnn a; have := ih hl'; grind
      exact go (allIdx n (L.sigma d)) hα₀
    exact Rat.mul_pos hfact_pos hsum_pos
  -- Now extract `H_coeff d i = 0` for `i < σ(d)` and `0 < H_coeff d (σ(d))` from `hH_expand`.
  -- First compute `Sf ⟨0, _⟩ = 0`, `Sf ⟨1, _⟩ = 2`, and `(Xf^k) ⟨0, _⟩ = (-1)^k`.
  have hSf0 : Sf ⟨0, hm0⟩ = 0 := by simp [Sf, Xf, Yf, FPS.add, FPS.neg, FPS.expFPS, factNat]; grind
  have hSf1 : Sf ⟨1, hm1⟩ = 2 := by simp [Sf, Xf, Yf, FPS.add, FPS.neg, FPS.expFPS, factNat]; grind
  have hXf0 : ∀ k : Nat, FPS.pow Xf k ⟨0, hm0⟩ = (-1 : Rat) ^ k := by
    intro k
    rw [FPS.pow_zero_coeff Xf hm0 k]
    have hx0 : Xf ⟨0, hm0⟩ = -1 := by simp [Xf, FPS.neg, FPS.expFPS, factNat]; grind
    rw [hx0]
  have hprod_below : ∀ (i j : Nat) (hj : j < m), j < i →
      FPS.mul (FPS.pow Xf (A - i)) (FPS.pow Sf i) ⟨j, hj⟩ = 0 := by
    intro i j hj hlt
    unfold FPS.mul
    apply sumFinRat_zero; intro r
    have hvan := FPS.pow_vanish_below Sf hm0 hSf0 i ⟨j - r.val, by omega⟩ (by dsimp only; omega)
    rw [hvan]; grind
  have hprod_diag : ∀ (i : Nat) (hi : i < m),
      FPS.mul (FPS.pow Xf (A - i)) (FPS.pow Sf i) ⟨i, hi⟩ = (-1 : Rat) ^ (A - i) * (2 : Rat) ^ i := by
    intro i hi
    unfold FPS.mul
    rw [sumFinRat_congr (g := fun r : Fin (i + 1) =>
        if r = ⟨0, Nat.zero_lt_succ i⟩ then (-1 : Rat) ^ (A - i) * (2 : Rat) ^ i else 0) (fun r => by
      by_cases hr : r = ⟨0, Nat.zero_lt_succ i⟩
      · subst hr
        simp only [ite_true, Nat.sub_zero]
        rw [hXf0 (A - i), FPS.pow_leading_coeff Sf hm1 hSf0 i hi, hSf1]
      · have hrpos : 0 < r.val := by
          apply Classical.byContradiction; intro h0; apply hr; apply Fin.ext; dsimp only; omega
        have hvan := FPS.pow_vanish_below Sf hm0 hSf0 i ⟨i - r.val, by omega⟩ (by dsimp only; omega)
        rw [if_neg hr, hvan]; grind)]
    rw [sumFinRat_single]
  -- Strong induction on `i < σ(d)` gives `H_coeff d i = 0`.
  have hzero_all : ∀ i < L.sigma d, L.H_coeff d i = 0 := by
    have hstrong : ∀ N0 : Nat, ∀ i < N0, i < L.sigma d → L.H_coeff d i = 0 := by
      intro N0; induction N0 with
      | zero => intro i hi; omega
      | succ N0 ih =>
        intro i hiN hi
        by_cases hltN : i < N0
        · exact ih i hltN hi
        · have hi_eq : i = N0 := by omega
          subst hi_eq
          have hfps0 := hfps_zero i (by omega) hi
          rw [hH_expand] at hfps0
          simp only [FPS.sumFin, FPS.sumList] at hfps0
          change sumFinRat (fun r : Fin (A + 1) =>
            L.H_coeff d r.val * FPS.mul (FPS.pow Xf (A - r.val)) (FPS.pow Sf r.val) ⟨i, by omega⟩) = 0 at hfps0
          rw [sumFinRat_congr (g := fun r : Fin (A + 1) =>
              if r = ⟨i, by omega⟩ then L.H_coeff d i * ((-1 : Rat) ^ (A - i) * (2 : Rat) ^ i) else 0) (fun r => by
            by_cases hr : r = ⟨i, by omega⟩
            · subst hr; simp only [ite_true]; rw [hprod_diag i (by omega)]
            · rw [if_neg hr]
              by_cases hlt : r.val < i
              · rw [ih r.val hlt (by omega)]; grind
              · have hgt : i < r.val := by
                  have hne : r.val ≠ i := fun h => hr (Fin.ext h)
                  omega
                rw [hprod_below r.val i (by omega) hgt]; grind)] at hfps0
          rw [sumFinRat_single] at hfps0
          have hnz : (-1 : Rat) ^ (A - i) * (2 : Rat) ^ i ≠ 0 := by
            have h1 : ∀ t : Nat, (-1 : Rat) ^ t ≠ 0 := fun t => by
              induction t with | zero => decide | succ t iht => rw [Rat.pow_succ]; grind
            have h2 : ∀ t : Nat, (2 : Rat) ^ t ≠ 0 := fun t => by
              induction t with | zero => decide | succ t iht => rw [Rat.pow_succ]; grind
            have := h1 (A - i); have := h2 i; grind
          have := congrArg (· * ((-1 : Rat) ^ (A - i) * (2 : Rat) ^ i)⁻¹) hfps0
          rw [Rat.mul_assoc, Rat.mul_inv_cancel _ hnz, Rat.mul_one, Rat.zero_mul] at this
          exact this
    intro i hi; exact hstrong (i + 1) i (Nat.lt_succ_self i) hi
  refine ⟨hzero_all, ?_⟩
  -- Finally evaluate `hH_expand` at `i = σ(d)`: `H_fps (σ d) = H_coeff d (σ d) * (-1)^(2 u(d)) * 2^(σ d)`.
  rw [hH_expand] at hfps_pos
  simp only [FPS.sumFin, FPS.sumList] at hfps_pos
  change 0 < sumFinRat (fun r : Fin (A + 1) =>
    L.H_coeff d r.val * FPS.mul (FPS.pow Xf (A - r.val)) (FPS.pow Sf r.val) ⟨L.sigma d, by omega⟩) at hfps_pos
  rw [sumFinRat_congr (g := fun r : Fin (A + 1) =>
      if r = ⟨L.sigma d, by omega⟩ then L.H_coeff d (L.sigma d) * ((-1 : Rat) ^ (A - L.sigma d) * (2 : Rat) ^ L.sigma d) else 0) (fun r => by
    by_cases hr : r = ⟨L.sigma d, by omega⟩
    · subst hr; simp only [ite_true]; rw [hprod_diag (L.sigma d) (by omega)]
    · rw [if_neg hr]
      by_cases hlt : r.val < L.sigma d
      · rw [hzero_all r.val hlt]; grind
      · have hgt : L.sigma d < r.val := by
          have hne : r.val ≠ L.sigma d := fun h => hr (Fin.ext h)
          omega
        rw [hprod_below r.val (L.sigma d) (by omega) hgt]; grind)] at hfps_pos
  rw [sumFinRat_single] at hfps_pos
  have heven : (-1 : Rat) ^ (A - L.sigma d) = 1 := by
    have hpar := (L.sigma_parity hd).2
    have h2 : A - L.sigma d = 2 * L.loss d := by omega
    rw [h2]
    induction L.loss d with
    | zero => simp
    | succ k ih =>
      have : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [this, Rat.pow_succ, Rat.pow_succ, ih]; grind
  rw [heven, Rat.one_mul] at hfps_pos
  have h2pos : (0 : Rat) < (2 : Rat) ^ L.sigma d := by
    induction L.sigma d with
    | zero => simp; decide
    | succ k ih => rw [Rat.pow_succ]; grind
  by_cases h : (0 : Rat) < L.H_coeff d (L.sigma d)
  · exact h
  · exfalso
    have : L.H_coeff d (L.sigma d) * (2 : Rat) ^ L.sigma d ≤ 0 := by
      have := Rat.mul_nonneg (show 0 ≤ -(L.H_coeff d (L.sigma d)) by grind) (Rat.le_of_lt h2pos)
      grind
    grind

/-- Leading coefficient `γ_d = H_coeff d (σ(d)) > 0`. -/
noncomputable def H_lead (d : IntVec n) : Rat := L.H_coeff d (L.sigma d)

theorem H_lead_pos {d : IntVec n} (hd : L.IsShortest d) : 0 < L.H_lead d :=
  (L.H_coeff_spec hd).2

/-- `H_d(X, s - X)` as a `RatPoly` in `X`, of degree `≤ 2 * u(d)`. -/
noncomputable def H_poly (d : IntVec n) (s : Rat) : RatPoly :=
  polyTrunc (2 * L.loss d + 1) fun k =>
    if k ≤ 2 * L.loss d then L.H_coeff d (L.normNat d - k) * s ^ (L.normNat d - k) else 0

theorem H_poly_eval {d : IntVec n} (hd : L.IsShortest d) (s x : Rat) :
    (L.H_poly d s).eval x = L.H_eval d x (s - x) := by
  have hpar := (L.sigma_parity hd).2
  have hzero := (L.H_coeff_spec hd).1
  rw [L.H_eval_expand d x s]
  unfold RatPoly.eval
  have hlen : (L.H_poly d s).len ≤ 2 * L.loss d + 1 := polyTrunc_len_le _ _
  rw [← sumFinRat_truncate hlen
    (fun k : Fin (2 * L.loss d + 1) => (L.H_poly d s).coeff k.val * x ^ k.val)
    (fun k hk => by rw [(L.H_poly d s).zero_above k.val hk]; simp)]
  -- Reindex `i ∈ [σ(d), A]` to `k = A - i ∈ [0, 2 u(d)]`.
  have htr : sumFinRat (fun i : Fin (L.normNat d + 1) =>
      L.H_coeff d i.val * x ^ (L.normNat d - i.val) * s ^ i.val) =
      sumFinRat (fun k : Fin (L.normNat d + 1) =>
        L.H_coeff d (L.normNat d - k.val) * x ^ k.val * s ^ (L.normNat d - k.val)) := by
    apply sumFinRat_bij (fun i => ⟨L.normNat d - i.val, by omega⟩)
      (fun k => ⟨L.normNat d - k.val, by omega⟩)
      (fun i => Fin.ext (by simp; omega)) (fun k => Fin.ext (by simp; omega))
    intro i; have h1 : L.normNat d - (L.normNat d - i.val) = i.val := by omega
    simp only [h1]
  rw [htr]
  rw [sumFinRat_truncate (A := 2 * L.loss d + 1) (B := L.normNat d + 1) (by omega)
    (fun k => L.H_coeff d (L.normNat d - k.val) * x ^ k.val * s ^ (L.normNat d - k.val))
    (fun k hk => by rw [hzero (L.normNat d - k.val) (by omega)]; grind)]
  apply sumFinRat_congr; intro k
  unfold H_poly
  rw [polyTrunc_coeff, if_pos k.isLt, if_pos (by omega)]; grind

theorem H_poly_coeff_top {d : IntVec n} (hd : L.IsShortest d) (s : Rat) :
    (L.H_poly d s).coeff (2 * L.loss d) = L.H_lead d * s ^ (L.sigma d) := by
  have hpar := (L.sigma_parity hd).2
  unfold H_poly H_lead
  rw [polyTrunc_coeff, if_pos (Nat.lt_succ_self _), if_pos (Nat.le_refl _)]
  have hsub : L.normNat d - 2 * L.loss d = L.sigma d := by omega
  rw [hsub]

theorem H_poly_coeff_gt {d : IntVec n} (s : Rat) {k : Nat} (hk : 2 * L.loss d < k) :
    (L.H_poly d s).coeff k = 0 := by
  unfold H_poly
  rw [polyTrunc_coeff, if_neg (by omega)]

end IntLattice

end FJ.Lattices.LongShadows
