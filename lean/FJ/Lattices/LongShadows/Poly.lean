import FJ.Lattices.LongShadows.Algebra

/-!
# Univariate Polynomials, Truncated Power Series, and Cyclotomic Fields

Purely algebraic over `Rat` with zero external dependencies.
-/
namespace FJ.Lattices.LongShadows

open Classical

/-! ### Factorial and Binomial Coefficients over `Rat` -/

def factNat : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factNat n

theorem factNat_pos (n : Nat) : 0 < factNat n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos n) ih

def binomNat : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binomNat n k + binomNat n (k + 1)

theorem binomNat_zero_right (n : Nat) : binomNat n 0 = 1 := by cases n <;> rfl

theorem binomNat_gt {n k : Nat} (h : n < k) : binomNat n k = 0 := by
  induction n generalizing k with
  | zero => cases k with | zero => omega | succ k' => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k' =>
      simp only [binomNat]
      rw [ih (by omega), ih (by omega)]

theorem binomNat_self (n : Nat) : binomNat n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [binomNat, ih, binomNat_gt (Nat.lt_succ_self n)]

theorem binomNat_fact (n k : Nat) (h : k ≤ n) :
    binomNat n k * (factNat k * factNat (n - k)) = factNat n := by
  induction n generalizing k with
  | zero =>
    have hk : k = 0 := by omega
    subst hk; rfl
  | succ n ih =>
    cases k with
    | zero => simp [binomNat, factNat]
    | succ k =>
      by_cases hkn : k = n
      · subst hkn; simp [binomNat_self, factNat]
      · have h1 := ih k (by omega)
        have h2 := ih (k + 1) (by omega)
        have hsub : n + 1 - (k + 1) = n - k := by omega
        have hsub2 : n - k = (n - (k + 1)) + 1 := by omega
        simp only [binomNat, hsub]
        have hstep1 : binomNat n k * (factNat (k + 1) * factNat (n - k)) =
            (k + 1) * factNat n := by
          simp only [factNat]
          calc
            binomNat n k * ((k + 1) * factNat k * factNat (n - k))
                = (k + 1) * (binomNat n k * (factNat k * factNat (n - k))) := by grind
            _ = (k + 1) * factNat n := by rw [h1]
        have hstep2 : binomNat n (k + 1) * (factNat (k + 1) * factNat (n - k)) =
            (n - k) * factNat n := by
          have hf : factNat (n - k) = (n - k) * factNat (n - (k + 1)) := by
            conv => lhs; rw [hsub2]
            simp only [factNat]; congr 1; omega
          rw [hf]
          calc
            binomNat n (k + 1) * (factNat (k + 1) * ((n - k) * factNat (n - (k + 1))))
                = (n - k) * (binomNat n (k + 1) * (factNat (k + 1) * factNat (n - (k + 1)))) := by grind
            _ = (n - k) * factNat n := by rw [h2]
        rw [Nat.add_mul, hstep1, hstep2, ← Nat.add_mul]
        have hsum : k + 1 + (n - k) = n + 1 := by omega
        rw [hsum]; rfl

theorem rat_pow_add_exp (x : Rat) (a b : Nat) : x ^ (a + b) = x ^ a * x ^ b := by
  induction b with
  | zero => rw [Nat.add_zero]; simp
  | succ b ih => rw [Nat.add_succ, Rat.pow_succ, ih, Rat.pow_succ]; grind

theorem sumFinRat_truncate {A B : Nat} (hAB : A ≤ B) (f : Fin B → Rat)
    (hf0 : ∀ j : Fin B, A ≤ j.val → f j = 0) :
    sumFinRat f = sumFinRat (fun j : Fin A => f ⟨j.val, by omega⟩) := by
  induction B with
  | zero =>
    have hA0 : A = 0 := by omega
    subst hA0
    apply sumFinRat_congr; intro j; exact Fin.elim0 j
  | succ B ihB =>
    by_cases hEq : A = B + 1
    · subst hEq; apply sumFinRat_congr; intro j; rfl
    · rw [sumFinRat_succ_last, hf0 (Fin.last B) (by simp [Fin.last]; omega)]
      rw [ihB (by omega) (fun j => f j.castSucc) (fun j hj => hf0 j.castSucc hj)]; grind

theorem rat_pow_add (a b : Rat) (n : Nat) :
    (a + b) ^ n = sumFinRat (fun k : Fin (n + 1) => (binomNat n k.val : Rat) * a ^ k.val * b ^ (n - k.val)) := by
  induction n with
  | zero =>
    unfold sumFinRat
    simp [List.finRange, binomNat]; grind
  | succ n ih =>
    have hpow : (a + b) ^ (n + 1) = (a + b) * (a + b) ^ n := by
      rw [Rat.pow_succ, Rat.mul_comm]
    rw [hpow, ih]
    have h1 : (a + b) * sumFinRat (fun k : Fin (n + 1) =>
        (binomNat n k.val : Rat) * a ^ k.val * b ^ (n - k.val)) =
        sumFinRat (fun k : Fin (n + 1) => (binomNat n k.val : Rat) * a ^ (k.val + 1) * b ^ (n - k.val)) +
        sumFinRat (fun k : Fin (n + 1) => (binomNat n k.val : Rat) * a ^ k.val * b ^ (n + 1 - k.val)) := by
      rw [Rat.add_mul, ← sumFinRat_mul_left, ← sumFinRat_mul_left]
      congr 1
      · apply sumFinRat_congr; intro k
        rw [Rat.pow_succ]; grind
      · apply sumFinRat_congr; intro k
        have hsub : n + 1 - k.val = (n - k.val) + 1 := by omega
        rw [hsub, Rat.pow_succ]; grind
    rw [h1]
    rw [sumFinRat_succ_last (fun k : Fin (n + 1) =>
        (binomNat n k.val : Rat) * a ^ (k.val + 1) * b ^ (n - k.val))]
    rw [sumFinRat_succ (fun k : Fin (n + 1) =>
        (binomNat n k.val : Rat) * a ^ k.val * b ^ (n + 1 - k.val))]
    rw [sumFinRat_succ (fun k : Fin (n + 2) =>
        (binomNat (n + 1) k.val : Rat) * a ^ k.val * b ^ (n + 1 - k.val))]
    rw [sumFinRat_succ_last (fun i : Fin n.succ =>
        (binomNat (n + 1) i.succ.val : Rat) * a ^ i.succ.val * b ^ (n + 1 - i.succ.val))]
    have hmid : sumFinRat (fun i : Fin n =>
        (binomNat n i.castSucc.val : Rat) * a ^ (i.castSucc.val + 1) * b ^ (n - i.castSucc.val)) +
        sumFinRat (fun i : Fin n =>
        (binomNat n i.succ.val : Rat) * a ^ i.succ.val * b ^ (n + 1 - i.succ.val)) =
        sumFinRat (fun i : Fin n =>
        (binomNat (n + 1) i.castSucc.succ.val : Rat) * a ^ i.castSucc.succ.val * b ^ (n + 1 - i.castSucc.succ.val)) := by
      rw [← sumFinRat_add]
      apply sumFinRat_congr; intro i
      have hcast : i.castSucc.val = i.val := rfl
      have hsucc : i.succ.val = i.val + 1 := rfl
      have hcs : i.castSucc.succ.val = i.val + 1 := rfl
      have hsub : n + 1 - (i.val + 1) = n - i.val := by omega
      rw [hcast, hsucc, hcs, hsub]
      simp only [binomNat, Rat.natCast_add]; grind
    have hlast_eq : (binomNat n (Fin.last n).val : Rat) * a ^ ((Fin.last n).val + 1) * b ^ (n - (Fin.last n).val) =
        (binomNat (n + 1) (Fin.last n).succ.val : Rat) * a ^ (Fin.last n).succ.val * b ^ (n + 1 - (Fin.last n).succ.val) := by
      have h1 : (Fin.last n).val = n := rfl
      have h2 : (Fin.last n).succ.val = n + 1 := rfl
      rw [h1, h2, Nat.sub_self, Nat.sub_self, binomNat_self, binomNat_self]
    have hfirst_eq : (binomNat n (0 : Fin (n + 1)).val : Rat) * a ^ (0 : Fin (n + 1)).val * b ^ (n + 1 - (0 : Fin (n + 1)).val) =
        (binomNat (n + 1) (0 : Fin (n + 2)).val : Rat) * a ^ (0 : Fin (n + 2)).val * b ^ (n + 1 - (0 : Fin (n + 2)).val) := by
      have h1 : (0 : Fin (n + 1)).val = 0 := rfl
      have h2 : (0 : Fin (n + 2)).val = 0 := rfl
      rw [h1, h2, binomNat_zero_right, binomNat_zero_right]
    grind

def fallingRat (x : Rat) : Nat → Rat
  | 0 => 1
  | k + 1 => fallingRat x k * (x - (k : Rat))

def binomRat (x : Rat) (k : Nat) : Rat :=
  fallingRat x k / (factNat k : Rat)

theorem binomRat_nat (n k : Nat) : binomRat (n : Rat) k = (binomNat n k : Rat) := by
  by_cases hkn : k ≤ n
  · have hfall : fallingRat (n : Rat) k * (factNat (n - k) : Rat) = (factNat n : Rat) := by
      induction k with
      | zero => simp [fallingRat]
      | succ k ih =>
        have hsub : n - k = (n - (k + 1)) + 1 := by omega
        have hf : factNat (n - k) = (n - k) * factNat (n - (k + 1)) := by
          have h1 : factNat (n - (k + 1) + 1) = (n - (k + 1) + 1) * factNat (n - (k + 1)) := rfl
          rw [hsub, h1]
        have hcast : (n : Rat) - (k : Rat) = ((n - k : Nat) : Rat) := by
          have : (n - k) + k = n := Nat.sub_add_cancel (by omega)
          have := congrArg (fun t : Nat => (t : Rat)) this
          rw [Rat.natCast_add] at this; grind
        simp only [fallingRat]
        rw [hcast]
        have hprev := ih (by omega)
        rw [hf, Rat.natCast_mul] at hprev
        calc
          fallingRat (n : Rat) k * ((n - k : Nat) : Rat) * (factNat (n - (k + 1)) : Rat)
              = fallingRat (n : Rat) k * (((n - k : Nat) : Rat) * (factNat (n - (k + 1)) : Rat)) := by grind
          _ = (factNat n : Rat) := hprev
    have hbf := congrArg (fun t : Nat => (t : Rat)) (binomNat_fact n k hkn)
    rw [Rat.natCast_mul, Rat.natCast_mul] at hbf
    unfold binomRat
    have hfk : (factNat k : Rat) ≠ 0 := rat_natCast_ne_zero (Nat.ne_of_gt (factNat_pos k))
    have hfnk : (factNat (n - k) : Rat) ≠ 0 := rat_natCast_ne_zero (Nat.ne_of_gt (factNat_pos (n - k)))
    have heq : fallingRat (n : Rat) k = (binomNat n k : Rat) * (factNat k : Rat) := by
      have hmul : fallingRat (n : Rat) k * (factNat (n - k) : Rat) =
          (binomNat n k : Rat) * (factNat k : Rat) * (factNat (n - k) : Rat) := by
        rw [hfall, ← hbf]; grind
      have := congrArg (· / (factNat (n - k) : Rat)) hmul
      rw [rat_mul_div_cancel hfnk, rat_mul_div_cancel hfnk] at this
      exact this
    rw [heq, rat_mul_div_cancel hfk]
  · rw [binomNat_gt (by omega)]
    unfold binomRat
    have hfall0 : fallingRat (n : Rat) k = 0 := by
      induction k with
      | zero => omega
      | succ k ih =>
        simp only [fallingRat]
        by_cases h : k = n
        · subst h; grind
        · rw [ih (by omega)]; grind
    rw [hfall0]; grind

/-! ### Normalized Univariate Polynomials `RatPoly` -/

/-- Normalized univariate polynomial over `Rat`: `len = 0` for zero, otherwise `deg = len - 1`
and `coeff (len - 1) ≠ 0`. -/
structure RatPoly where
  coeff : Nat → Rat
  len : Nat
  zero_above : ∀ k, len ≤ k → coeff k = 0
  tight : 0 < len → coeff (len - 1) ≠ 0

namespace RatPoly

theorem ext {p q : RatPoly} (h : ∀ k, p.coeff k = q.coeff k) : p = q := by
  have hlen : p.len = q.len := by
    apply Nat.le_antisymm
    · apply Classical.byContradiction
      intro hgt
      have hp : 0 < p.len := by omega
      have hnz := p.tight hp
      have hz := q.zero_above (p.len - 1) (by omega)
      rw [h] at hnz
      exact hnz hz
    · apply Classical.byContradiction
      intro hgt
      have hq : 0 < q.len := by omega
      have hnz := q.tight hq
      have hz := p.zero_above (q.len - 1) (by omega)
      rw [← h] at hnz
      exact hnz hz
  cases p; cases q
  simp only at hlen h
  subst hlen
  congr
  funext k; exact h k

/-- Trim a coefficient function bounded above `b` to its tight length. -/
def trimLen (f : Nat → Rat) : Nat → Nat
  | 0 => 0
  | b + 1 => if f b = 0 then trimLen f b else b + 1

theorem trimLen_le (f : Nat → Rat) (b : Nat) : trimLen f b ≤ b := by
  induction b with
  | zero => exact Nat.le_refl 0
  | succ b ih =>
    simp only [trimLen]
    split <;> omega

theorem trimLen_zero_above (f : Nat → Rat) (b : Nat) (hb : ∀ k, b ≤ k → f k = 0) :
    ∀ k, trimLen f b ≤ k → f k = 0 := by
  induction b with
  | zero => exact hb
  | succ b ih =>
    intro k hk
    simp only [trimLen] at hk
    by_cases hfb : f b = 0
    · rw [if_pos hfb] at hk
      exact ih (fun j hj => by
        by_cases hjb : j = b
        · subst hjb; exact hfb
        · exact hb j (by omega)) k hk
    · rw [if_neg hfb] at hk
      exact hb k hk

theorem trimLen_tight (f : Nat → Rat) (b : Nat) :
    0 < trimLen f b → f (trimLen f b - 1) ≠ 0 := by
  induction b with
  | zero => intro h; simp [trimLen] at h
  | succ b ih =>
    simp only [trimLen]
    by_cases hfb : f b = 0
    · rw [if_pos hfb]; exact ih
    · rw [if_neg hfb]; intro _; simpa using hfb

def ofBound (f : Nat → Rat) (b : Nat) (hb : ∀ k, b ≤ k → f k = 0) : RatPoly where
  coeff := f
  len := trimLen f b
  zero_above := trimLen_zero_above f b hb
  tight := trimLen_tight f b

@[simp] theorem ofBound_coeff (f : Nat → Rat) (b : Nat) (hb : ∀ k, b ≤ k → f k = 0) (k : Nat) :
    (ofBound f b hb).coeff k = f k := rfl

theorem ofBound_len_le (f : Nat → Rat) (b : Nat) (hb : ∀ k, b ≤ k → f k = 0) :
    (ofBound f b hb).len ≤ b := trimLen_le f b

def zero : RatPoly := ofBound (fun _ => 0) 0 (fun _ _ => rfl)
def C (a : Rat) : RatPoly := ofBound (fun k => if k = 0 then a else 0) 1 (fun k hk => by
  have hne : k ≠ 0 := by omega
  rw [if_neg hne])
def one : RatPoly := C 1
def X : RatPoly := ofBound (fun k => if k = 1 then 1 else 0) 2 (fun k hk => by
  have hne : k ≠ 1 := by omega
  rw [if_neg hne])

def deg (p : RatPoly) : Nat := p.len - 1
def lead (p : RatPoly) : Rat := p.coeff (p.len - 1)

theorem zero_len : zero.len = 0 := rfl
theorem zero_deg : zero.deg = 0 := rfl
theorem C_len_le (a : Rat) : (C a).len ≤ 1 := ofBound_len_le _ _ _
theorem C_deg (a : Rat) : (C a).deg = 0 := by have := C_len_le a; unfold deg; omega
theorem one_len : one.len = 1 := by
  have hle : one.len ≤ 1 := C_len_le 1
  have hne : one.len ≠ 0 := by
    intro h0; have := one.zero_above 0 (by omega); simp [one, C] at this
  omega
theorem one_deg : one.deg = 0 := by unfold deg; rw [one_len]
theorem X_len_le : X.len ≤ 2 := ofBound_len_le _ _ _

theorem eq_zero_iff_len_zero (p : RatPoly) : p = zero ↔ p.len = 0 := by
  constructor
  · intro h; rw [h]; rfl
  · intro h
    apply ext; intro k
    exact p.zero_above k (by omega)

theorem lead_ne_zero {p : RatPoly} (hp : p ≠ zero) : p.lead ≠ 0 := by
  have hlen : 0 < p.len := by
    have : p.len ≠ 0 := fun h => hp ((eq_zero_iff_len_zero p).mpr h)
    omega
  exact p.tight hlen

theorem len_pos_of_ne_zero {p : RatPoly} (hp : p ≠ zero) : 0 < p.len := by
  have : p.len ≠ 0 := fun h => hp ((eq_zero_iff_len_zero p).mpr h)
  omega

theorem len_eq_deg_succ {p : RatPoly} (hp : p ≠ zero) : p.len = p.deg + 1 := by
  have := len_pos_of_ne_zero hp; unfold deg; omega

theorem one_ne_zero : one ≠ zero := by
  intro h
  have := congrArg (fun p => p.coeff 0) h
  simp [one, C, zero] at this

def add (p q : RatPoly) : RatPoly :=
  ofBound (fun k => p.coeff k + q.coeff k) (max p.len q.len) (fun k hk => by
    rw [p.zero_above k (by omega), q.zero_above k (by omega)]; grind)

def neg (p : RatPoly) : RatPoly :=
  ofBound (fun k => -p.coeff k) p.len (fun k hk => by rw [p.zero_above k hk]; grind)

def sub (p q : RatPoly) : RatPoly := add p (neg q)

def smul (c : Rat) (p : RatPoly) : RatPoly :=
  ofBound (fun k => c * p.coeff k) p.len (fun k hk => by rw [p.zero_above k hk]; grind)

def mul (p q : RatPoly) : RatPoly :=
  ofBound (fun k => sumFinRat fun i : Fin (k + 1) => p.coeff i.val * q.coeff (k - i.val))
    (p.len + q.len) (fun k hk => by
      apply sumFinRat_zero; intro i
      by_cases hi : p.len ≤ i.val
      · rw [p.zero_above i.val hi]; grind
      · rw [q.zero_above (k - i.val) (by omega)]; grind)

def pow (p : RatPoly) : Nat → RatPoly
  | 0 => one
  | n + 1 => mul (pow p n) p

instance : Zero RatPoly := ⟨zero⟩
instance : One RatPoly := ⟨one⟩
instance : Add RatPoly := ⟨add⟩
instance : Neg RatPoly := ⟨neg⟩
instance : Sub RatPoly := ⟨sub⟩
instance : Mul RatPoly := ⟨mul⟩
instance : Pow RatPoly Nat := ⟨pow⟩

theorem zero_deg' : (0 : RatPoly).deg = 0 := rfl
theorem one_deg' : (1 : RatPoly).deg = 0 := one_deg
theorem add_len_le (p q : RatPoly) : (p + q).len ≤ max p.len q.len := trimLen_le _ _
theorem neg_len_le (p : RatPoly) : (-p).len ≤ p.len := trimLen_le _ _
theorem sub_len_le (p q : RatPoly) : (p - q).len ≤ max p.len q.len := by
  have h1 : (p - q).len ≤ max p.len (-q).len := add_len_le p (-q)
  have h2 : (-q).len ≤ q.len := neg_len_le q
  omega
theorem mul_len_le (p q : RatPoly) : (p * q).len ≤ p.len + q.len := trimLen_le _ _

@[simp] theorem zero_coeff (k : Nat) : (0 : RatPoly).coeff k = 0 := rfl
@[simp] theorem one_coeff (k : Nat) : (1 : RatPoly).coeff k = if k = 0 then 1 else 0 := rfl
@[simp] theorem C_coeff (a : Rat) (k : Nat) : (C a).coeff k = if k = 0 then a else 0 := rfl
@[simp] theorem X_coeff (k : Nat) : X.coeff k = if k = 1 then 1 else 0 := rfl
@[simp] theorem add_coeff (p q : RatPoly) (k : Nat) : (p + q).coeff k = p.coeff k + q.coeff k := rfl
@[simp] theorem neg_coeff (p : RatPoly) (k : Nat) : (-p).coeff k = -p.coeff k := rfl
@[simp] theorem sub_coeff (p q : RatPoly) (k : Nat) : (p - q).coeff k = p.coeff k - q.coeff k := by
  change p.coeff k + (-q.coeff k) = _; grind
@[simp] theorem smul_coeff (c : Rat) (p : RatPoly) (k : Nat) : (smul c p).coeff k = c * p.coeff k := rfl
@[simp] theorem mul_coeff (p q : RatPoly) (k : Nat) :
    (p * q).coeff k = sumFinRat fun i : Fin (k + 1) => p.coeff i.val * q.coeff (k - i.val) := rfl

theorem add_comm (p q : RatPoly) : p + q = q + p :=
  ext fun k => by simp; grind
theorem add_assoc (p q r : RatPoly) : p + q + r = p + (q + r) :=
  ext fun k => by simp; grind
theorem add_zero (p : RatPoly) : p + 0 = p :=
  ext fun k => by simp; grind
theorem zero_add (p : RatPoly) : 0 + p = p :=
  ext fun k => by simp; grind
theorem add_neg_cancel (p : RatPoly) : p + (-p) = 0 :=
  ext fun k => by simp; grind
theorem sub_self (p : RatPoly) : p - p = 0 :=
  ext fun k => by simp; grind
theorem sub_eq_add_neg (p q : RatPoly) : p - q = p + (-q) := rfl
theorem neg_neg (p : RatPoly) : -(-p) = p :=
  ext fun k => by simp

theorem mul_comm (p q : RatPoly) : p * q = q * p := by
  apply ext; intro k
  simp only [mul_coeff]
  unfold sumFinRat
  apply sumListRat_map_bij (List.finRange (k + 1)) (List.finRange (k + 1))
    (List.nodup_finRange _) (List.nodup_finRange _)
    (fun i => ⟨k - i.val, by omega⟩) (fun i => ⟨k - i.val, by omega⟩)
    (fun _ _ => List.mem_finRange _) (fun _ _ => List.mem_finRange _)
    (fun i _ => Fin.ext (by simp; omega)) (fun i _ => Fin.ext (by simp; omega))
  intro i _
  have hsub : k - (k - i.val) = i.val := by omega
  simp only [hsub]; grind

theorem mul_zero (p : RatPoly) : p * 0 = 0 :=
  ext fun k => by simp only [mul_coeff, zero_coeff]; exact sumFinRat_zero _ (fun _ => by grind)

theorem zero_mul (p : RatPoly) : 0 * p = 0 := by rw [mul_comm, mul_zero]

theorem mul_one (p : RatPoly) : p * 1 = p := by
  apply ext; intro k
  simp only [mul_coeff, one_coeff]
  rw [sumFinRat_congr (g := fun i : Fin (k + 1) => if i = Fin.last k then p.coeff k else 0) (fun i => by
    by_cases h : i = Fin.last k
    · subst h; simp [Fin.last]
    · have hne : k - i.val ≠ 0 := by
        have : i.val ≠ k := fun heq => h (Fin.ext heq)
        omega
      simp [h, hne])]
  rw [sumFinRat_single]

theorem one_mul (p : RatPoly) : 1 * p = p := by rw [mul_comm, mul_one]

theorem add_mul (p q r : RatPoly) : (p + q) * r = p * r + q * r := by
  apply ext; intro k
  simp only [mul_coeff, add_coeff]
  rw [← sumFinRat_add]
  apply sumFinRat_congr; intro i; grind

theorem mul_add (p q r : RatPoly) : p * (q + r) = p * q + p * r := by
  rw [mul_comm, add_mul, mul_comm q p, mul_comm r p]

theorem neg_mul (p q : RatPoly) : (-p) * q = -(p * q) := by
  apply ext; intro k
  simp only [mul_coeff, neg_coeff]
  rw [← sumFinRat_neg]
  apply sumFinRat_congr; intro i; grind

theorem sub_mul (p q r : RatPoly) : (p - q) * r = p * r - q * r := by
  rw [sub_eq_add_neg, add_mul, neg_mul, sub_eq_add_neg]

theorem mul_sub (p q r : RatPoly) : p * (q - r) = p * q - p * r := by
  rw [mul_comm, sub_mul, mul_comm q p, mul_comm r p]

theorem mul_assoc (p q r : RatPoly) : (p * q) * r = p * (q * r) := by
  apply ext; intro k
  simp only [mul_coeff]
  -- Both sides equal `∑_{a + b + c = k} p_a * q_b * r_c`
  have hlhs : sumFinRat (fun i : Fin (k + 1) =>
      (sumFinRat fun j : Fin (i.val + 1) => p.coeff j.val * q.coeff (i.val - j.val)) * r.coeff (k - i.val)) =
      sumFinRat (fun j : Fin (k + 1) =>
        sumFinRat (fun i : Fin (k + 1) =>
          if j.val ≤ i.val then p.coeff j.val * q.coeff (i.val - j.val) * r.coeff (k - i.val) else 0)) := by
    rw [sumFinRat_swap]
    apply sumFinRat_congr; intro i
    rw [← sumFinRat_mul_right]
    symm
    rw [sumFinRat_truncate (A := i.val + 1) (B := k + 1) (by omega) _ (fun j hj => by
      have : ¬(j.val ≤ i.val) := by omega
      rw [if_neg this])]
    apply sumFinRat_congr; intro j
    have hle : j.val ≤ i.val := by omega
    simp [hle]
  rw [hlhs]
  apply sumFinRat_congr; intro j
  rw [← sumFinRat_mul_left]
  have go2 : ∀ (s : Nat) (f : Nat → Rat),
      sumFinRat (fun i : Fin (j.val + s + 1) => if j.val ≤ i.val then f (i.val - j.val) else 0) =
      sumFinRat (fun t : Fin (s + 1) => f t.val) := by
    intro s f
    induction s with
    | zero =>
      rw [sumFinRat_succ_last]
      have h0 : sumFinRat (fun i : Fin j.val => if j.val ≤ i.castSucc.val then f (i.castSucc.val - j.val) else 0) = 0 :=
        sumFinRat_zero _ (fun i => by
          have hnot : ¬(j.val ≤ i.castSucc.val) := by
            have := i.isLt; simp only [Fin.val_castSucc]; omega
          rw [if_neg hnot])
      rw [h0]
      simp [Fin.last, sumFinRat, List.finRange]; grind
    | succ s ihs =>
      rw [sumFinRat_succ_last (fun i : Fin (j.val + (s + 1) + 1) => if j.val ≤ i.val then f (i.val - j.val) else 0)]
      rw [sumFinRat_succ_last (fun t : Fin (s + 2) => f t.val)]
      have hhead : sumFinRat (fun i : Fin (j.val + (s + 1)) =>
          if j.val ≤ i.castSucc.val then f (i.castSucc.val - j.val) else 0) =
          sumFinRat (fun t : Fin (s + 1) => f t.val) := ihs
      rw [hhead]
      have htail : sumFinRat (fun i : Fin (s + 1) => f i.castSucc.val) = sumFinRat (fun t : Fin (s + 1) => f t.val) := rfl
      rw [htail]
      simp only [Fin.last, Nat.le_add_right, ite_true]
      have hsub : j.val + (s + 1) - j.val = s + 1 := by omega
      rw [hsub]
  let f : Nat → Rat := fun t => p.coeff j.val * (q.coeff t * r.coeff (k - j.val - t))
  have hrew : sumFinRat (fun i : Fin (k + 1) =>
      if j.val ≤ i.val then p.coeff j.val * q.coeff (i.val - j.val) * r.coeff (k - i.val) else 0) =
      sumFinRat (fun i : Fin (j.val + (k - j.val) + 1) =>
        if j.val ≤ i.val then f (i.val - j.val) else 0) := by
    unfold sumFinRat
    apply sumListRat_map_bij (List.finRange (k + 1)) (List.finRange (j.val + (k - j.val) + 1))
      (List.nodup_finRange _) (List.nodup_finRange _)
      (fun i => ⟨i.val, by omega⟩) (fun i => ⟨i.val, by omega⟩)
      (fun _ _ => List.mem_finRange _) (fun _ _ => List.mem_finRange _)
      (fun _ _ => rfl) (fun _ _ => rfl)
    intro i _
    by_cases hij : j.val ≤ i.val
    · simp only [hij, ite_true, f]
      have hsub : k - j.val - (i.val - j.val) = k - i.val := by omega
      rw [hsub]; grind
    · simp [hij]
  rw [hrew, go2 (k - j.val) f]

theorem C_mul (a : Rat) (p : RatPoly) : C a * p = smul a p := by
  apply ext; intro k
  simp only [mul_coeff, C_coeff, smul_coeff]
  rw [sumFinRat_congr (g := fun i : Fin (k + 1) => if i = 0 then a * p.coeff k else 0) (fun i => by
    by_cases h : i = 0
    · subst h; simp
    · have hne : i.val ≠ 0 := fun hv => h (Fin.ext hv)
      simp [h, hne])]
  rw [sumFinRat_single]

theorem smul_mul_left (c : Rat) (p q : RatPoly) : smul c (p * q) = smul c p * q := by
  rw [← C_mul, ← C_mul, mul_assoc]

theorem pow_zero (p : RatPoly) : p ^ 0 = 1 := rfl
theorem pow_succ (p : RatPoly) (n : Nat) : p ^ (n + 1) = p ^ n * p := rfl
theorem pow_add (p : RatPoly) (m n : Nat) : p ^ (m + n) = p ^ m * p ^ n := by
  induction n with
  | zero => rw [Nat.add_zero, pow_zero, mul_one]
  | succ n ih => rw [Nat.add_succ, pow_succ, ih, pow_succ, mul_assoc]

theorem mul_pow (p q : RatPoly) (n : Nat) : (p * q) ^ n = p ^ n * q ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, pow_zero, mul_one]
  | succ n ih =>
    rw [pow_succ, ih, pow_succ, pow_succ]
    calc
      p ^ n * q ^ n * (p * q) = p ^ n * (q ^ n * p) * q := by rw [← mul_assoc, mul_assoc (p ^ n) (q ^ n) p]
      _ = p ^ n * (p * q ^ n) * q := by rw [mul_comm (q ^ n) p]
      _ = p ^ n * p * (q ^ n * q) := by rw [← mul_assoc (p ^ n) p (q ^ n), mul_assoc (p ^ n * p) (q ^ n) q]

theorem X_pow_coeff (n k : Nat) : (X ^ n).coeff k = if k = n then 1 else 0 := by
  induction n generalizing k with
  | zero => simp [pow_zero]
  | succ n ih =>
    rw [pow_succ, mul_coeff]
    by_cases hkn : k = n + 1
    · subst hkn
      rw [if_pos rfl]
      rw [sumFinRat_congr (g := fun i : Fin (n + 2) => if i = ⟨n, by omega⟩ then (1 : Rat) else 0) (fun i => by
        rw [ih i.val, X_coeff]
        by_cases hi : i = ⟨n, by omega⟩
        · subst hi; simp
        · have hne : i.val ≠ n := fun hv => hi (Fin.ext hv)
          simp [hi, hne])]
      rw [sumFinRat_single]
    · rw [if_neg hkn]
      apply sumFinRat_zero; intro i
      rw [ih i.val, X_coeff]
      by_cases hi : i.val = n
      · have hne : k - n ≠ 1 := by omega
        simp [hi, hne]
      · simp [hi]

theorem X_pow_len (n : Nat) : (X ^ n).len = n + 1 := by
  have hne : X ^ n ≠ 0 := by
    intro h
    have := congrArg (fun p => p.coeff n) h
    rw [X_pow_coeff, if_pos rfl, zero_coeff] at this
    exact (by decide : (1 : Rat) ≠ 0) this
  apply Nat.le_antisymm
  · apply Classical.byContradiction; intro hgt
    have ht := (X ^ n).tight (by omega)
    rw [X_pow_coeff] at ht
    have : (X ^ n).len - 1 ≠ n := by omega
    simp [this] at ht
  · apply Classical.byContradiction; intro hlt
    have hz := (X ^ n).zero_above n (by omega)
    rw [X_pow_coeff, if_pos rfl] at hz
    exact (by decide : (1 : Rat) ≠ 0) hz

/-- Multiplication of nonzero polynomials is nonzero with additive degree. -/
theorem mul_ne_zero_and_deg {p q : RatPoly} (hp : p ≠ 0) (hq : q ≠ 0) :
    p * q ≠ 0 ∧ (p * q).deg = p.deg + q.deg ∧ (p * q).lead = p.lead * q.lead := by
  have hplen := len_eq_deg_succ hp
  have hqlen := len_eq_deg_succ hq
  have htop : (p * q).coeff (p.deg + q.deg) = p.lead * q.lead := by
    rw [mul_coeff]
    rw [sumFinRat_congr (g := fun i : Fin (p.deg + q.deg + 1) =>
        if i = ⟨p.deg, by omega⟩ then p.lead * q.lead else 0) (fun i => by
      by_cases hi : i = ⟨p.deg, by omega⟩
      · subst hi
        have hsub : p.deg + q.deg - p.deg = q.deg := by omega
        simp only [ite_true]
        rw [hsub]; rfl
      · simp only [hi, ite_false]
        have hne : i.val ≠ p.deg := fun hv => hi (Fin.ext hv)
        by_cases hgt : p.deg < i.val
        · rw [p.zero_above i.val (by omega)]; grind
        · rw [q.zero_above (p.deg + q.deg - i.val) (by omega)]; grind)]
    rw [sumFinRat_single]
  have hlead_nz : p.lead * q.lead ≠ 0 := by
    have h1 := lead_ne_zero hp
    have h2 := lead_ne_zero hq
    intro h0
    have := congrArg (· * q.lead⁻¹) h0
    rw [Rat.mul_assoc, Rat.mul_inv_cancel _ h2, Rat.mul_one, Rat.zero_mul] at this
    exact h1 this
  have habove : ∀ k, p.deg + q.deg + 1 ≤ k → (p * q).coeff k = 0 := by
    intro k hk
    rw [mul_coeff]
    apply sumFinRat_zero; intro i
    by_cases h1 : p.len ≤ i.val
    · rw [p.zero_above i.val h1]; grind
    · rw [q.zero_above (k - i.val) (by omega)]; grind
  have hpq_ne : p * q ≠ 0 := by
    intro h0
    have := congrArg (fun r => r.coeff (p.deg + q.deg)) h0
    rw [htop, zero_coeff] at this
    exact hlead_nz this
  have hpq_len : (p * q).len = p.deg + q.deg + 1 := by
    apply Nat.le_antisymm
    · apply Classical.byContradiction; intro hgt
      have ht := (p * q).tight (by omega)
      exact ht (habove _ (by omega))
    · apply Classical.byContradiction; intro hlt
      have hz := (p * q).zero_above (p.deg + q.deg) (by omega)
      rw [htop] at hz
      exact hlead_nz hz
  have hpq_deg : (p * q).deg = p.deg + q.deg := by unfold deg; omega
  refine ⟨hpq_ne, hpq_deg, ?_⟩
  unfold lead
  rw [hpq_len]
  exact htop

theorem mul_eq_zero_iff {p q : RatPoly} : p * q = 0 ↔ p = 0 ∨ q = 0 := by
  constructor
  · intro h
    by_cases hp : p = 0
    · exact Or.inl hp
    · by_cases hq : q = 0
      · exact Or.inr hq
      · exact ((mul_ne_zero_and_deg hp hq).1 h).elim
  · rintro (rfl | rfl)
    · exact zero_mul q
    · exact mul_zero p

theorem mul_left_cancel {p q r : RatPoly} (hp : p ≠ 0) (h : p * q = p * r) : q = r := by
  have h0 : p * (q - r) = 0 := by rw [mul_sub, h, sub_self]
  rcases mul_eq_zero_iff.mp h0 with hp0 | hqr
  · exact (hp hp0).elim
  · apply ext; intro k
    have := congrArg (fun s => s.coeff k) hqr
    simp only [sub_coeff, zero_coeff] at this; grind

theorem pow_ne_zero {p : RatPoly} (hp : p ≠ 0) (n : Nat) : p ^ n ≠ 0 := by
  induction n with
  | zero => exact one_ne_zero
  | succ n ih => exact (mul_ne_zero_and_deg ih hp).1

theorem pow_deg {p : RatPoly} (hp : p ≠ 0) (n : Nat) : (p ^ n).deg = n * p.deg := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.zero_mul]
    exact one_deg
  | succ n ih =>
    rw [pow_succ, (mul_ne_zero_and_deg (pow_ne_zero hp n) hp).2.1, ih]
    rw [Nat.add_mul, Nat.one_mul]

/-- Evaluation of a polynomial at `x : Rat`. -/
def eval (p : RatPoly) (x : Rat) : Rat :=
  sumFinRat fun i : Fin p.len => p.coeff i.val * x ^ i.val

theorem eval_eq_sum_of_le (p : RatPoly) {b : Nat} (hb : p.len ≤ b) (x : Rat) :
    p.eval x = sumFinRat fun i : Fin b => p.coeff i.val * x ^ i.val := by
  unfold eval
  exact (sumFinRat_truncate hb (fun i : Fin b => p.coeff i.val * x ^ i.val)
    (fun j hj => by rw [p.zero_above j.val hj]; grind)).symm

theorem eval_zero (x : Rat) : (0 : RatPoly).eval x = 0 := by
  rw [eval_eq_sum_of_le 0 (Nat.le_refl 0)]; rfl

theorem eval_C (a x : Rat) : (C a).eval x = a := by
  rw [eval_eq_sum_of_le (C a) (C_len_le a)]
  simp [sumFinRat, List.finRange, C]; grind

theorem eval_one (x : Rat) : (1 : RatPoly).eval x = 1 := eval_C 1 x

theorem eval_X (x : Rat) : X.eval x = x := by
  rw [eval_eq_sum_of_le X X_len_le]
  simp [sumFinRat, List.finRange, X]; grind

theorem eval_add (p q : RatPoly) (x : Rat) : (p + q).eval x = p.eval x + q.eval x := by
  rw [eval_eq_sum_of_le (p + q) (add_len_le p q), eval_eq_sum_of_le p (Nat.le_max_left _ _),
      eval_eq_sum_of_le q (Nat.le_max_right _ _), ← sumFinRat_add]
  apply sumFinRat_congr; intro i; simp; grind

theorem eval_neg (p : RatPoly) (x : Rat) : (-p).eval x = -p.eval x := by
  rw [eval_eq_sum_of_le (-p) (neg_len_le p)]
  unfold eval
  rw [← sumFinRat_neg]
  apply sumFinRat_congr; intro i; simp; grind

theorem eval_sub (p q : RatPoly) (x : Rat) : (p - q).eval x = p.eval x - q.eval x := by
  rw [sub_eq_add_neg, eval_add, eval_neg]; grind

theorem eval_mul (p q : RatPoly) (x : Rat) : (p * q).eval x = p.eval x * q.eval x := by
  let b := p.len + q.len
  rw [eval_eq_sum_of_le (p * q) (mul_len_le p q)]
  unfold eval
  rw [← sumFinRat_mul_right]
  have hrhs : sumFinRat (fun i : Fin p.len =>
      p.coeff i.val * x ^ i.val * sumFinRat (fun j : Fin q.len => q.coeff j.val * x ^ j.val)) =
      sumFinRat (fun i : Fin p.len =>
        sumFinRat (fun j : Fin q.len => p.coeff i.val * q.coeff j.val * x ^ (i.val + j.val))) := by
    apply sumFinRat_congr; intro i
    rw [← sumFinRat_mul_left]
    apply sumFinRat_congr; intro j
    rw [rat_pow_add_exp]; grind
  rw [hrhs]
  -- Group LHS by `(i, j)` where `i + j = k`
  have hlhs : sumFinRat (fun k : Fin b => (p * q).coeff k.val * x ^ k.val) =
      sumFinRat (fun k : Fin b =>
        sumFinRat (fun i : Fin p.len =>
          sumFinRat (fun j : Fin q.len =>
            if i.val + j.val = k.val then p.coeff i.val * q.coeff j.val * x ^ (i.val + j.val) else 0))) := by
    apply sumFinRat_congr; intro k
    rw [mul_coeff, ← sumFinRat_mul_right]
    -- Show LHS sum over `i : Fin (k.val + 1)` equals the inner double sum over `Fin p.len × Fin q.len`
    have hinner : ∀ i : Fin p.len,
        sumFinRat (fun j : Fin q.len =>
          if i.val + j.val = k.val then p.coeff i.val * q.coeff j.val * x ^ (i.val + j.val) else 0) =
        if i.val ≤ k.val then p.coeff i.val * q.coeff (k.val - i.val) * x ^ k.val else 0 := by
      intro i
      by_cases hik : i.val ≤ k.val
      · rw [if_pos hik]
        by_cases hqj : k.val - i.val < q.len
        · rw [sumFinRat_congr (g := fun j : Fin q.len =>
              if j = ⟨k.val - i.val, hqj⟩ then p.coeff i.val * q.coeff (k.val - i.val) * x ^ k.val else 0) (fun j => by
            by_cases hj : j = ⟨k.val - i.val, hqj⟩
            · subst hj; have hsum : i.val + (k.val - i.val) = k.val := by omega
              simp [hsum]
            · have hne : i.val + j.val ≠ k.val := by
                intro heq; apply hj; exact Fin.ext (by simp; omega)
              simp [hj, hne])]
          rw [sumFinRat_single]
        · rw [q.zero_above (k.val - i.val) (by omega)]
          have h0 : p.coeff i.val * 0 * x ^ k.val = 0 := by grind
          rw [h0]
          apply sumFinRat_zero; intro j
          have hne : i.val + j.val ≠ k.val := by omega
          simp [hne]
      · rw [if_neg hik]
        apply sumFinRat_zero; intro j
        have hne : i.val + j.val ≠ k.val := by omega
        simp [hne]
    rw [sumFinRat_congr hinner]
    -- Now compare `Fin (k.val + 1)` vs `Fin p.len` (with `i ≤ k.val`)
    let M := max (k.val + 1) p.len
    let g : Fin M → Rat := fun i => if i.val ≤ k.val then p.coeff i.val * q.coeff (k.val - i.val) * x ^ k.val else 0
    have h1 := sumFinRat_truncate (Nat.le_max_left (k.val + 1) p.len) g
      (fun j hj => by
        have hnot : ¬(j.val ≤ k.val) := by omega
        simp only [g]; rw [if_neg hnot])
    have h2 := sumFinRat_truncate (Nat.le_max_right (k.val + 1) p.len) g
      (fun j hj => by
        simp only [g]
        by_cases ht : j.val ≤ k.val
        · rw [if_pos ht, p.zero_above j.val hj]; grind
        · rw [if_neg ht])
    have h12 : sumFinRat (fun i : Fin (k.val + 1) => g ⟨i.val, by omega⟩) =
        sumFinRat (fun i : Fin p.len => g ⟨i.val, by omega⟩) := h1.symm.trans h2
    rw [← h12]
    apply sumFinRat_congr; intro i
    have hi : i.val ≤ k.val := by omega
    simp [g, hi]
  rw [hlhs, sumFinRat_swap]
  apply sumFinRat_congr; intro i
  rw [sumFinRat_swap]
  apply sumFinRat_congr; intro j
  have hlt : i.val + j.val < b := by omega
  rw [sumFinRat_congr (g := fun k : Fin b =>
      if k = ⟨i.val + j.val, hlt⟩ then p.coeff i.val * q.coeff j.val * x ^ (i.val + j.val) else 0) (fun k => by
    by_cases hk : k = ⟨i.val + j.val, hlt⟩
    · subst hk; simp
    · have hne : i.val + j.val ≠ k.val := fun heq => hk (Fin.ext heq.symm)
      simp [hk, hne])]
  rw [sumFinRat_single]

theorem eval_pow (p : RatPoly) (n : Nat) (x : Rat) : (p ^ n).eval x = (p.eval x) ^ n := by
  induction n with
  | zero => rw [pow_zero, eval_one]; simp
  | succ n ih => rw [pow_succ, eval_mul, ih, Rat.pow_succ]

/-! ### Euclidean Division, GCD, and Bézout Identity -/

/-- Monomial `c * X^d`. -/
def monomial (c : Rat) (d : Nat) : RatPoly := smul c (X ^ d)

theorem monomial_coeff (c : Rat) (d k : Nat) :
    (monomial c d).coeff k = if k = d then c else 0 := by
  unfold monomial
  rw [smul_coeff, X_pow_coeff]
  by_cases h : k = d <;> simp [h]

/-- Euclidean division: for `b ≠ 0`, `∃ q r, a = q * b + r ∧ r.len < b.len`. -/
theorem divMod_exists (a b : RatPoly) (hb : b ≠ 0) :
    ∃ q r : RatPoly, a = q * b + r ∧ r.len < b.len := by
  have go : ∀ n : Nat, ∀ p : RatPoly, p.len ≤ n →
      ∃ q r : RatPoly, p = q * b + r ∧ r.len < b.len := by
    intro n
    induction n with
    | zero =>
      intro p hp
      have hp0 : p = 0 := (eq_zero_iff_len_zero p).mpr (by omega)
      refine ⟨0, 0, ?_, len_pos_of_ne_zero hb⟩
      rw [hp0, zero_mul, add_zero]
    | succ n ih =>
      intro p hp
      by_cases hlt : p.len < b.len
      · exact ⟨0, p, by rw [zero_mul, zero_add], hlt⟩
      · have hp_pos : 0 < p.len := by have := len_pos_of_ne_zero hb; omega
        have hb_pos : 0 < b.len := len_pos_of_ne_zero hb
        let c := p.lead / b.lead
        let d := p.len - b.len
        let term := monomial c d
        let p' := p - term * b
        have hp'_len : p'.len ≤ n := by
          apply Classical.byContradiction; intro hgt
          have hnz := p'.tight (by omega)
          have hk : p.len - 1 ≤ p'.len - 1 := by omega
          by_cases heq : p'.len - 1 = p.len - 1
          · rw [heq] at hnz
            -- Show `p'.coeff (p.len - 1) = 0`
            have htb : (term * b).coeff (p.len - 1) = p.lead := by
              rw [mul_coeff]
              have hdle : d ≤ p.len - 1 := by omega
              rw [sumFinRat_congr (g := fun i : Fin (p.len - 1 + 1) =>
                  if i = ⟨d, by omega⟩ then c * b.lead else 0) (fun i => by
                rw [monomial_coeff]
                by_cases hi : i = ⟨d, by omega⟩
                · subst hi
                  have hsub : p.len - 1 - d = b.len - 1 := by omega
                  simp [hsub, lead]
                · have hne : i.val ≠ d := fun hv => hi (Fin.ext hv)
                  simp [hi, hne])]
              rw [sumFinRat_single]
              exact rat_div_mul_cancel (lead_ne_zero hb)
            have h0 : p'.coeff (p.len - 1) = 0 := by
              simp only [p', sub_coeff, htb, lead]; grind
            exact hnz h0
          · -- `p'.len - 1 ≥ p.len`, so both `p` and `term * b` vanish there
            have h1 : p.coeff (p'.len - 1) = 0 := p.zero_above _ (by omega)
            have h2 : (term * b).coeff (p'.len - 1) = 0 := by
              rw [mul_coeff]
              apply sumFinRat_zero; intro i
              rw [monomial_coeff]
              by_cases hi : i.val = d
              · rw [if_pos hi, b.zero_above (p'.len - 1 - i.val) (by omega)]; grind
              · rw [if_neg hi]; grind
            have h0 : p'.coeff (p'.len - 1) = 0 := by simp only [p', sub_coeff, h1, h2]; grind
            exact hnz h0
        obtain ⟨q', r, hp'eq, hrlt⟩ := ih p' hp'_len
        refine ⟨term + q', r, ?_, hrlt⟩
        have hrearr : p = term * b + p' := by
          apply ext; intro k; simp [p']; grind
        rw [hrearr, hp'eq, add_mul, add_assoc]
  exact go a.len a (Nat.le_refl _)

def polyDvd (d a : RatPoly) : Prop := ∃ q : RatPoly, a = d * q

theorem polyDvd_refl (a : RatPoly) : polyDvd a a := ⟨1, (mul_one a).symm⟩
theorem polyDvd_zero (a : RatPoly) : polyDvd a 0 := ⟨0, (mul_zero a).symm⟩
theorem polyDvd_trans {a b c : RatPoly} (h1 : polyDvd a b) (h2 : polyDvd b c) : polyDvd a c := by
  obtain ⟨q1, rfl⟩ := h1; obtain ⟨q2, rfl⟩ := h2
  exact ⟨q1 * q2, mul_assoc a q1 q2⟩
theorem polyDvd_add {d a b : RatPoly} (h1 : polyDvd d a) (h2 : polyDvd d b) : polyDvd d (a + b) := by
  obtain ⟨q1, rfl⟩ := h1; obtain ⟨q2, rfl⟩ := h2
  exact ⟨q1 + q2, (mul_add d q1 q2).symm⟩
theorem polyDvd_sub {d a b : RatPoly} (h1 : polyDvd d a) (h2 : polyDvd d b) : polyDvd d (a - b) := by
  obtain ⟨q1, rfl⟩ := h1; obtain ⟨q2, rfl⟩ := h2
  exact ⟨q1 - q2, (mul_sub d q1 q2).symm⟩
theorem polyDvd_mul_right {d a : RatPoly} (h : polyDvd d a) (b : RatPoly) : polyDvd d (a * b) := by
  obtain ⟨q, rfl⟩ := h; exact ⟨q * b, mul_assoc d q b⟩
theorem polyDvd_mul_left {d a : RatPoly} (h : polyDvd d a) (b : RatPoly) : polyDvd d (b * a) := by
  rw [mul_comm]; exact polyDvd_mul_right h b
theorem polyDvd_deg_le {d a : RatPoly} (ha : a ≠ 0) (h : polyDvd d a) : d.deg ≤ a.deg := by
  obtain ⟨q, rfl⟩ := h
  have hd : d ≠ 0 := fun hd0 => ha (by rw [hd0, zero_mul])
  have hq : q ≠ 0 := fun hq0 => ha (by rw [hq0, mul_zero])
  rw [(mul_ne_zero_and_deg hd hq).2.1]; omega

/-- Bézout's identity for univariate polynomials over `Rat`. -/
theorem exists_gcd_bezout (a b : RatPoly) :
    ∃ g u v : RatPoly,
      polyDvd g a ∧ polyDvd g b ∧
      u * a + v * b = g ∧
      (∀ d, polyDvd d a → polyDvd d b → polyDvd d g) := by
  have go : ∀ n : Nat, ∀ a b : RatPoly, b.len ≤ n →
      ∃ g u v : RatPoly,
        polyDvd g a ∧ polyDvd g b ∧
        u * a + v * b = g ∧
        (∀ d, polyDvd d a → polyDvd d b → polyDvd d g) := by
    intro n
    induction n with
    | zero =>
      intro a b hb
      have hb0 : b = 0 := (eq_zero_iff_len_zero b).mpr (by omega)
      subst hb0
      exact ⟨a, 1, 0, polyDvd_refl a, polyDvd_zero a, by rw [one_mul, zero_mul, add_zero],
        fun d hda _ => hda⟩
    | succ n ih =>
      intro a b hb
      by_cases hb0 : b = 0
      · subst hb0
        exact ⟨a, 1, 0, polyDvd_refl a, polyDvd_zero a, by rw [one_mul, zero_mul, add_zero],
          fun d hda _ => hda⟩
      · obtain ⟨q, r, haeq, hrlt⟩ := divMod_exists a b hb0
        obtain ⟨g, u, v, hgb, hgr, hbez, hmax⟩ := ih b r (by omega)
        refine ⟨g, v, u - v * q, ?_, hgb, ?_, ?_⟩
        · rw [haeq]; exact polyDvd_add (polyDvd_mul_left hgb q) hgr
        · have hr : r = a - q * b := by
            rw [haeq]; apply ext; intro k; simp; grind
          rw [hr, mul_sub] at hbez
          rw [sub_mul, mul_assoc]
          have hrearr : v * a + (u * b - v * (q * b)) = u * b + (v * a - v * (q * b)) := by
            apply ext; intro k; simp; grind
          rw [hrearr]; exact hbez
        · intro d hda hdb
          apply hmax d hdb
          have hr : r = a - q * b := by
            rw [haeq]; apply ext; intro k; simp; grind
          rw [hr]; exact polyDvd_sub hda (polyDvd_mul_left hdb q)
  exact go b.len a b (Nat.le_refl _)

theorem coprime_mul_dvd {a b p : RatPoly}
    (hcop : ∃ u v, u * a + v * b = 1) (ha : polyDvd a p) (hb : polyDvd b p) :
    polyDvd (a * b) p := by
  obtain ⟨u, v, huv⟩ := hcop
  obtain ⟨q1, hq1⟩ := ha
  obtain ⟨q2, hq2⟩ := hb
  refine ⟨u * q2 + v * q1, ?_⟩
  calc
    p = 1 * p := (one_mul p).symm
    _ = (u * a + v * b) * p := by rw [huv]
    _ = u * a * p + v * b * p := add_mul _ _ _
    _ = u * a * (b * q2) + v * b * (a * q1) := by
      congr 1
      · rw [hq2]
      · rw [hq1]
    _ = a * b * (u * q2) + a * b * (v * q1) := by
      congr 1
      · calc u * a * (b * q2) = a * u * (b * q2) := by rw [mul_comm u a]
          _ = a * (u * (b * q2)) := mul_assoc a u (b * q2)
          _ = a * (u * b * q2) := by rw [← mul_assoc u b q2]
          _ = a * (b * u * q2) := by rw [mul_comm u b]
          _ = a * (b * (u * q2)) := by rw [mul_assoc b u q2]
          _ = a * b * (u * q2) := (mul_assoc a b (u * q2)).symm
      · calc v * b * (a * q1) = b * v * (a * q1) := by rw [mul_comm v b]
          _ = b * (v * (a * q1)) := mul_assoc b v (a * q1)
          _ = b * (v * a * q1) := by rw [← mul_assoc v a q1]
          _ = b * (a * v * q1) := by rw [mul_comm v a]
          _ = b * (a * (v * q1)) := by rw [mul_assoc a v q1]
          _ = b * a * (v * q1) := (mul_assoc b a (v * q1)).symm
          _ = a * b * (v * q1) := by rw [mul_comm b a]
    _ = a * b * (u * q2 + v * q1) := (mul_add _ _ _).symm

theorem coprime_pow {a b : RatPoly} (hcop : ∃ u v, u * a + v * b = 1) (m n : Nat) :
    ∃ u v, u * a ^ m + v * b ^ n = 1 := by
  have cop_pow_right : ∀ x y : RatPoly, (∃ u v, u * x + v * y = 1) → ∀ (k : Nat),
      ∃ u v, u * x + v * y ^ k = 1 := by
    intro x y hxy k
    induction k with
    | zero => exact ⟨0, 1, by rw [zero_mul, zero_add, pow_zero, one_mul]⟩
    | succ k ih =>
      obtain ⟨u1, v1, h1⟩ := hxy
      obtain ⟨u2, v2, h2⟩ := ih
      refine ⟨u1 + v1 * y * u2, v1 * v2, ?_⟩
      rw [pow_succ]
      calc
        (u1 + v1 * y * u2) * x + v1 * v2 * (y ^ k * y)
            = u1 * x + v1 * y * (u2 * x) + v1 * y * (v2 * y ^ k) := by
              rw [add_mul, mul_assoc (v1 * y) u2 x]
              congr 1
              calc v1 * v2 * (y ^ k * y) = v1 * (v2 * (y ^ k * y)) := mul_assoc _ _ _
                _ = v1 * (v2 * y ^ k * y) := by rw [← mul_assoc v2 (y ^ k) y]
                _ = v1 * (y * (v2 * y ^ k)) := by rw [mul_comm (v2 * y ^ k) y]
                _ = v1 * y * (v2 * y ^ k) := (mul_assoc v1 y _).symm
        _ = u1 * x + v1 * y * (u2 * x + v2 * y ^ k) := by rw [add_assoc, ← mul_add]
        _ = u1 * x + v1 * y := by rw [h2, mul_one]
        _ = 1 := h1
  obtain ⟨u1, v1, h1⟩ := cop_pow_right a b hcop n
  obtain ⟨u2, v2, h2⟩ := cop_pow_right (b ^ n) a ⟨v1, u1, by rw [add_comm]; exact h1⟩ m
  exact ⟨v2, u2, by rw [add_comm]; exact h2⟩

theorem X_sub_C_len (a : Rat) : (X - C a).len = 2 := by
  have h1 : (X - C a).coeff 1 = 1 := by simp; grind
  have hgt : ∀ k, 2 ≤ k → (X - C a).coeff k = 0 := by
    intro k hk; simp only [sub_coeff, X_coeff, C_coeff]
    have hne1 : k ≠ 1 := by omega
    have hne0 : k ≠ 0 := by omega
    simp [hne1, hne0]; grind
  apply Nat.le_antisymm
  · apply Classical.byContradiction; intro hgt2
    exact (X - C a).tight (by omega) (hgt _ (by omega))
  · apply Classical.byContradiction; intro hlt
    have hz := (X - C a).zero_above 1 (by omega)
    rw [h1] at hz; exact (by decide : (1 : Rat) ≠ 0) hz

theorem X_sub_C_ne_zero (a : Rat) : X - C a ≠ 0 := by
  intro h; have := congrArg RatPoly.len h; rw [X_sub_C_len] at this
  have h0 : (0 : RatPoly).len = 0 := rfl
  omega

theorem X_sub_C_deg (a : Rat) : (X - C a).deg = 1 := by
  unfold deg; rw [X_sub_C_len]

theorem X_sub_C_dvd_iff (p : RatPoly) (a : Rat) :
    polyDvd (X - C a) p ↔ p.eval a = 0 := by
  constructor
  · rintro ⟨q, rfl⟩
    rw [eval_mul, eval_sub, eval_X, eval_C]; grind
  · intro heval
    obtain ⟨q, r, hpeq, hrlt⟩ := divMod_exists p (X - C a) (X_sub_C_ne_zero a)
    rw [X_sub_C_len] at hrlt
    have hr_const : r = C (r.coeff 0) := by
      apply ext; intro k
      by_cases hk : k = 0
      · subst hk; simp
      · simp [hk, r.zero_above k (by omega)]
    have hreval : r.eval a = 0 := by
      have := congrArg (fun s => s.eval a) hpeq
      rw [heval, eval_add, eval_mul, eval_sub, eval_X, eval_C] at this
      grind
    rw [hr_const, eval_C] at hreval
    have hr0 : r = 0 := by rw [hr_const, hreval]; apply ext; intro k; by_cases h : k = 0 <;> simp [h]
    rw [hr0, add_zero, mul_comm] at hpeq
    exact ⟨q, hpeq⟩

/-- Order at `1` plus order at `-1` is at most the degree of a nonzero polynomial. -/
theorem ord_one_add_ord_neg_one_le_deg {p : RatPoly} (hp : p ≠ 0) {a b : Nat}
    (h1 : polyDvd ((X - 1) ^ a) p) (h2 : polyDvd ((X + 1) ^ b) p) :
    a + b ≤ p.deg := by
  have hcop : ∃ u v, u * (X - 1) + v * (X + 1) = 1 := by
    refine ⟨C (-1 / 2), C (1 / 2), ?_⟩
    apply ext; intro k
    rw [add_coeff, C_mul, C_mul, smul_coeff, smul_coeff, sub_coeff, add_coeff, X_coeff, one_coeff]
    by_cases h0 : k = 0
    · subst h0; simp; grind
    · by_cases h1 : k = 1
      · subst h1; simp; grind
      · simp [h0, h1]; grind
  have hdvd := coprime_mul_dvd (coprime_pow hcop a b) h1 h2
  have hle := polyDvd_deg_le hp hdvd
  have hXadd : X + 1 = X - C (-1) := ext fun k => by
    simp only [add_coeff, sub_coeff, X_coeff, one_coeff, C_coeff]
    by_cases h0 : k = 0 <;> simp [h0] <;> grind
  have hne1 : X - 1 ≠ 0 := X_sub_C_ne_zero 1
  have hne2 : X + 1 ≠ 0 := hXadd ▸ X_sub_C_ne_zero (-1)
  have hdeg1 : (X - 1).deg = 1 := X_sub_C_deg 1
  have hdeg2 : (X + 1).deg = 1 := hXadd ▸ X_sub_C_deg (-1)
  rw [(mul_ne_zero_and_deg (pow_ne_zero hne1 a) (pow_ne_zero hne2 b)).2.1,
      pow_deg hne1 a, pow_deg hne2 b, hdeg1, hdeg2] at hle
  omega

/-- Order at `0` plus order at `-1` is at most the degree of a nonzero polynomial. -/
theorem ord_zero_add_ord_neg_one_le_deg {p : RatPoly} (hp : p ≠ 0) {a b : Nat}
    (h1 : polyDvd (X ^ a) p) (h2 : polyDvd ((X + 1) ^ b) p) :
    a + b ≤ p.deg := by
  have hcop : ∃ u v, u * X + v * (X + 1) = 1 := by
    refine ⟨C (-1), 1, ?_⟩
    apply ext; intro k
    rw [add_coeff, C_mul, smul_coeff, one_mul, add_coeff, X_coeff, one_coeff]
    by_cases h0 : k = 0 <;> by_cases h1 : k = 1 <;> simp [h0, h1] <;> grind
  have hdvd := coprime_mul_dvd (coprime_pow hcop a b) h1 h2
  have hle := polyDvd_deg_le hp hdvd
  have hX0 : X = X - C 0 := ext fun k => by
    simp only [sub_coeff, X_coeff, C_coeff]; by_cases h0 : k = 0 <;> simp [h0] <;> grind
  have hXadd : X + 1 = X - C (-1) := ext fun k => by
    simp only [add_coeff, sub_coeff, X_coeff, one_coeff, C_coeff]
    by_cases h0 : k = 0 <;> simp [h0] <;> grind
  have hneX : X ≠ 0 := hX0 ▸ X_sub_C_ne_zero 0
  have hdegX : X.deg = 1 := hX0 ▸ X_sub_C_deg 0
  have hne2 : X + 1 ≠ 0 := hXadd ▸ X_sub_C_ne_zero (-1)
  have hdeg2 : (X + 1).deg = 1 := hXadd ▸ X_sub_C_deg (-1)
  rw [(mul_ne_zero_and_deg (pow_ne_zero hneX a) (pow_ne_zero hne2 b)).2.1,
      pow_deg hneX a, pow_deg hne2 b, hdegX, hdeg2] at hle
  omega

/-- A nonzero polynomial vanishes at all rationals only if it is zero. -/
theorem eq_zero_of_eval_all (p : RatPoly) (h : ∀ x : Rat, p.eval x = 0) : p = 0 := by
  have go : ∀ n : Nat, ∀ (M : Nat) (p : RatPoly), p.len ≤ n →
      (∀ k : Nat, M ≤ k → p.eval (k : Rat) = 0) → p = 0 := by
    intro n
    induction n with
    | zero => intro M p hp _; exact (eq_zero_iff_len_zero p).mpr (by omega)
    | succ n ih =>
      intro M p hp heval
      by_cases hp0 : p = 0
      · exact hp0
      · have hdvd : polyDvd (X - C (M : Rat)) p :=
          (X_sub_C_dvd_iff p (M : Rat)).mpr (heval M (Nat.le_refl M))
        obtain ⟨q, hq⟩ := hdvd
        have hq_len : q.len ≤ n := by
          by_cases hqz : q = 0
          · rw [hqz]; exact Nat.zero_le n
          · have hdeg := (mul_ne_zero_and_deg (X_sub_C_ne_zero (M : Rat)) hqz).2.1
            rw [← hq, X_sub_C_deg] at hdeg
            have := len_eq_deg_succ hp0
            have := len_eq_deg_succ hqz
            omega
        have hq0 : q = 0 := by
          apply ih (M + 1) q hq_len
          intro k hk
          have hk0 := heval k (by omega)
          rw [hq, eval_mul, eval_sub, eval_X, eval_C] at hk0
          have hne : (k : Rat) - (M : Rat) ≠ 0 := by
            intro hsub
            have hkm : (k : Rat) = (M : Rat) := by grind
            have := Rat.natCast_inj.mp hkm
            omega
          have := congrArg (((k : Rat) - (M : Rat))⁻¹ * ·) hk0
          rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ hne, Rat.one_mul, Rat.mul_zero] at this
          exact this
        rw [hq, hq0, mul_zero]
  exact go p.len 0 p (Nat.le_refl _) (fun k _ => h (k : Rat))

/-- Polynomial composition with `X + C a`: `shift a p` has `(shift a p).eval x = p.eval (x + a)`. -/
def shift (a : Rat) (p : RatPoly) : RatPoly :=
  ofBound (fun k => sumFinRat fun j : Fin p.len =>
      p.coeff j.val * (binomNat j.val k : Rat) * a ^ (j.val - k))
    p.len (fun k hk => by
      apply sumFinRat_zero; intro j
      rw [binomNat_gt (by omega)]; grind)

theorem shift_eval (a : Rat) (p : RatPoly) (x : Rat) : (shift a p).eval x = p.eval (x + a) := by
  rw [eval_eq_sum_of_le (shift a p) (ofBound_len_le _ _ _)]
  unfold eval shift
  simp only [ofBound_coeff]
  rw [sumFinRat_congr (fun k : Fin p.len => (sumFinRat_mul_right (x ^ k.val) _).symm)]
  rw [sumFinRat_swap]
  apply sumFinRat_congr; intro j
  rw [rat_pow_add x a j.val, ← sumFinRat_mul_left]
  rw [sumFinRat_truncate (A := j.val + 1) (B := p.len) (by omega) _ (fun k hk => by
    rw [binomNat_gt (by omega)]; grind)]
  apply sumFinRat_congr; intro k; grind

theorem shift_neg_shift (a : Rat) (p : RatPoly) : shift (-a) (shift a p) = p := by
  -- Use `eq_zero_of_eval_all`.
  have hsub : shift (-a) (shift a p) - p = 0 := by
    apply eq_zero_of_eval_all
    intro x
    rw [eval_sub, shift_eval, shift_eval]
    have hx : x + (-a) + a = x := by grind
    rw [hx]; grind
  apply ext; intro k
  have := congrArg (fun r => r.coeff k) hsub
  simp only [sub_coeff, zero_coeff] at this; grind

theorem shift_mul (a : Rat) (p q : RatPoly) : shift a (p * q) = shift a p * shift a q := by
  have hsub : shift a (p * q) - shift a p * shift a q = 0 := by
    apply eq_zero_of_eval_all
    intro x
    rw [eval_sub, shift_eval, eval_mul, eval_mul, shift_eval, shift_eval]; grind
  apply ext; intro k
  have := congrArg (fun r => r.coeff k) hsub
  simp only [sub_coeff, zero_coeff] at this; grind

theorem shift_X (a : Rat) : shift a X = X + C a := by
  have hsub : shift a X - (X + C a) = 0 := by
    apply eq_zero_of_eval_all
    intro x
    rw [eval_sub, shift_eval, eval_add, eval_X, eval_X, eval_C]; grind
  apply ext; intro k
  have := congrArg (fun r => r.coeff k) hsub
  simp only [sub_coeff, zero_coeff] at this; grind

theorem shift_pow (a : Rat) (p : RatPoly) (m : Nat) : shift a (p ^ m) = (shift a p) ^ m := by
  induction m with
  | zero =>
    rw [pow_zero, pow_zero]
    have hsub : shift a 1 - 1 = 0 := by
      apply eq_zero_of_eval_all; intro x; rw [eval_sub, shift_eval, eval_one, eval_one]; grind
    apply ext; intro k
    have := congrArg (fun r => r.coeff k) hsub
    simp only [sub_coeff, zero_coeff] at this; grind
  | succ m ih => rw [pow_succ, shift_mul, ih, pow_succ]

theorem dvd_X_pow_iff (p : RatPoly) (m : Nat) :
    polyDvd (X ^ m) p ↔ ∀ k < m, p.coeff k = 0 := by
  constructor
  · rintro ⟨q, rfl⟩ k hk
    rw [mul_coeff]
    apply sumFinRat_zero; intro i
    rw [X_pow_coeff]
    have hne : i.val ≠ m := by omega
    simp [hne]
  · intro hzero
    let q : RatPoly := ofBound (fun k => p.coeff (k + m)) p.len (fun k hk => p.zero_above _ (by omega))
    refine ⟨q, ?_⟩
    apply ext; intro k
    rw [mul_coeff]
    by_cases hkm : k < m
    · rw [hzero k hkm]
      symm; apply sumFinRat_zero; intro i
      rw [X_pow_coeff]
      have hne : i.val ≠ m := by omega
      simp [hne]
    · rw [sumFinRat_congr (g := fun i : Fin (k + 1) =>
          if i = ⟨m, by omega⟩ then q.coeff (k - m) else 0) (fun i => by
        rw [X_pow_coeff]
        by_cases hi : i = ⟨m, by omega⟩
        · subst hi; simp
        · have hne : i.val ≠ m := fun hv => hi (Fin.ext hv)
          simp [hi, hne])]
      rw [sumFinRat_single]
      simp only [q, ofBound_coeff]
      have hadd : k - m + m = k := by omega
      rw [hadd]

/-- Taylor criterion at `1`: if `∑_j p_j * C(j, k) = 0` for all `k < m`, then `(X - 1)^m ∣ p`. -/
theorem dvd_X_sub_one_pow_of_binom_zero (p : RatPoly) {D m : Nat} (hD : p.len ≤ D)
    (h : ∀ k < m, sumFinRat (fun j : Fin D => p.coeff j.val * (binomNat j.val k : Rat)) = 0) :
    polyDvd ((X - 1) ^ m) p := by
  have hsh : polyDvd (X ^ m) (shift 1 p) := by
    rw [dvd_X_pow_iff]
    intro k hk
    simp only [shift, ofBound_coeff]
    have h1 : ∀ j : Fin p.len, p.coeff j.val * (binomNat j.val k : Rat) * (1 : Rat) ^ (j.val - k) =
        p.coeff j.val * (binomNat j.val k : Rat) := fun j => by
      have : (1 : Rat) ^ (j.val - k) = 1 := by
        induction (j.val - k) with | zero => rfl | succ n ih => rw [Rat.pow_succ, ih]; grind
      rw [this]; grind
    rw [sumFinRat_congr h1]
    have hcut := sumFinRat_truncate hD (fun j : Fin D => p.coeff j.val * (binomNat j.val k : Rat))
      (fun j hj => by rw [p.zero_above j.val hj]; grind)
    rw [← hcut, h k hk]
  obtain ⟨q, hq⟩ := hsh
  refine ⟨shift (-1) q, ?_⟩
  have h1 := congrArg (shift (-1)) hq
  rw [shift_neg_shift, shift_mul, shift_pow, shift_X] at h1
  have hxm : X + C (-1) = X - 1 := ext fun k => by
    simp only [add_coeff, sub_coeff, X_coeff, C_coeff, one_coeff]
    by_cases h0 : k = 0 <;> simp [h0] <;> grind
  rw [hxm] at h1
  exact h1

/-- Taylor criterion at `-1`: if `∑_j p_j * (-1)^j * C(j, k) = 0` for all `k < m`, then `(X + 1)^m ∣ p`. -/
theorem dvd_X_add_one_pow_of_binom_zero (p : RatPoly) {D m : Nat} (hD : p.len ≤ D)
    (h : ∀ k < m, sumFinRat (fun j : Fin D => p.coeff j.val * (-1 : Rat) ^ j.val * (binomNat j.val k : Rat)) = 0) :
    polyDvd ((X + 1) ^ m) p := by
  have hsh : polyDvd (X ^ m) (shift (-1) p) := by
    rw [dvd_X_pow_iff]
    intro k hk
    simp only [shift, ofBound_coeff]
    have hpow_neg1 : ∀ a b : Nat, b ≤ a → (-1 : Rat) ^ (a - b) = (-1 : Rat) ^ a * (-1 : Rat) ^ b := by
      intro a b hba
      have h1 : (-1 : Rat) ^ b * (-1 : Rat) ^ b = 1 := by
        induction b with
        | zero => simp
        | succ b ih => rw [Rat.pow_succ]; grind
      have h2 : (-1 : Rat) ^ a = (-1 : Rat) ^ (a - b) * (-1 : Rat) ^ b := by
        rw [← rat_pow_add_exp]; congr 1; omega
      rw [h2, Rat.mul_assoc, h1, Rat.mul_one]
    have h1 : ∀ j : Fin p.len, p.coeff j.val * (binomNat j.val k : Rat) * (-1 : Rat) ^ (j.val - k) =
        (-1 : Rat) ^ k * (p.coeff j.val * (-1 : Rat) ^ j.val * (binomNat j.val k : Rat)) := by
      intro j
      by_cases hkj : k ≤ j.val
      · rw [hpow_neg1 j.val k hkj]; grind
      · rw [binomNat_gt (by omega)]; grind
    rw [sumFinRat_congr h1, sumFinRat_mul_left]
    have hcut := sumFinRat_truncate hD
      (fun j : Fin D => p.coeff j.val * (-1 : Rat) ^ j.val * (binomNat j.val k : Rat))
      (fun j hj => by rw [p.zero_above j.val hj]; grind)
    rw [← hcut, h k hk]; grind
  obtain ⟨q, hq⟩ := hsh
  refine ⟨shift 1 q, ?_⟩
  have h1 := congrArg (shift 1) hq
  have hneg : shift 1 (shift (-1) p) = p := by
    have : (1 : Rat) = -(-1) := by decide
    rw [this]; exact shift_neg_shift (-1) p
  rw [hneg, shift_mul, shift_pow, shift_X] at h1
  exact h1

/-! ### Formal Derivative, Irreducible Factors, and `CyclotomicField N` -/

def deriv (p : RatPoly) : RatPoly :=
  ofBound (fun k => ((k + 1 : Nat) : Rat) * p.coeff (k + 1)) p.len (fun k hk => by
    rw [p.zero_above (k + 1) (by omega)]; grind)

theorem deriv_add (p q : RatPoly) : deriv (p + q) = deriv p + deriv q :=
  ext fun k => by simp [deriv]; grind

theorem deriv_sub (p q : RatPoly) : deriv (p - q) = deriv p - deriv q :=
  ext fun k => by simp [deriv]; grind

theorem deriv_mul (p q : RatPoly) : deriv (p * q) = deriv p * q + p * deriv q := by
  apply ext; intro k
  simp only [deriv, ofBound_coeff, mul_coeff, add_coeff]
  rw [← sumFinRat_mul_left]
  -- Left: `∑_{i=0}^{k+1} (k + 1) * p_i * q_{k + 1 - i}`
  -- Write `(k + 1) = i + (k + 1 - i)`.
  have hsplit : sumFinRat (fun i : Fin (k + 2) =>
      ((k + 1 : Nat) : Rat) * (p.coeff i.val * q.coeff (k + 1 - i.val))) =
      sumFinRat (fun i : Fin (k + 2) => (i.val : Rat) * p.coeff i.val * q.coeff (k + 1 - i.val)) +
      sumFinRat (fun i : Fin (k + 2) => p.coeff i.val * (((k + 1 - i.val : Nat) : Rat) * q.coeff (k + 1 - i.val))) := by
    rw [← sumFinRat_add]
    apply sumFinRat_congr; intro i
    have hnat : i.val + (k + 1 - i.val) = k + 1 := by omega
    have hcast : ((k + 1 : Nat) : Rat) = (i.val : Rat) + ((k + 1 - i.val : Nat) : Rat) := by
      rw [← Rat.natCast_add, hnat]
    rw [hcast]; grind
  rw [hsplit]
  congr 1
  · rw [sumFinRat_succ]
    have h0 : ((0 : Fin (k + 2)).val : Rat) * p.coeff (0 : Fin (k + 2)).val * q.coeff (k + 1 - (0 : Fin (k + 2)).val) = 0 := by
      simp
    rw [h0]
    have htail : sumFinRat (fun i : Fin (k + 1) =>
        (i.succ.val : Rat) * p.coeff i.succ.val * q.coeff (k + 1 - i.succ.val)) =
        sumFinRat (fun i : Fin (k + 1) => ((i.val + 1 : Nat) : Rat) * p.coeff (i.val + 1) * q.coeff (k - i.val)) := by
      apply sumFinRat_congr; intro i
      have hsub : k + 1 - (i.val + 1) = k - i.val := by omega
      simp [hsub]
    rw [htail]; grind
  · rw [sumFinRat_succ_last]
    have hlast : p.coeff (Fin.last (k + 1)).val * (((k + 1 - (Fin.last (k + 1)).val : Nat) : Rat) *
        q.coeff (k + 1 - (Fin.last (k + 1)).val)) = 0 := by
      simp [Fin.last]
    rw [hlast]
    have hhead : sumFinRat (fun i : Fin (k + 1) =>
        p.coeff i.castSucc.val * (((k + 1 - i.castSucc.val : Nat) : Rat) * q.coeff (k + 1 - i.castSucc.val))) =
        sumFinRat (fun i : Fin (k + 1) =>
          p.coeff i.val * (((k - i.val + 1 : Nat) : Rat) * q.coeff (k - i.val + 1))) := by
      apply sumFinRat_congr; intro i
      have hsub : k + 1 - i.val = k - i.val + 1 := by omega
      simp [hsub]
    rw [hhead]; grind

theorem deriv_X_pow_sub_one (N : Nat) (hN : 0 < N) :
    deriv (X ^ N - 1) = smul (N : Rat) (X ^ (N - 1)) := by
  apply ext; intro k
  simp only [deriv, ofBound_coeff, sub_coeff, X_pow_coeff, one_coeff, smul_coeff]
  by_cases hk : k = N - 1
  · subst hk
    have h1 : N - 1 + 1 = N := by omega
    have hne0 : N ≠ 0 := by omega
    rw [h1, if_pos rfl, if_neg hne0, if_pos rfl]; grind
  · have h1 : k + 1 ≠ N := by omega
    have h2 : k + 1 ≠ 0 := by omega
    rw [if_neg h1, if_neg h2, if_neg hk]; grind

/-- `X^N - 1` has no repeated non-constant factor: if `q^2 ∣ (X^N - 1)` then `q.deg = 0`. -/
theorem sq_dvd_X_pow_sub_one_deg_zero {N : Nat} (hN : 0 < N) {q : RatPoly}
    (hdvd : polyDvd (q * q) (X ^ N - 1)) : q.deg = 0 := by
  obtain ⟨r, hr⟩ := hdvd
  -- Differentiate: `deriv (X^N - 1) = 2 * q * deriv q * r + q * q * deriv r`, so `q ∣ deriv (X^N - 1)`.
  have hd : polyDvd q (deriv (X ^ N - 1)) := by
    rw [hr, deriv_mul, deriv_mul]
    have h1 : polyDvd q ((deriv q * q + q * deriv q) * r) := by
      apply polyDvd_mul_right
      apply polyDvd_add (polyDvd_mul_left (polyDvd_refl q) _) (polyDvd_mul_right (polyDvd_refl q) _)
    have h2 : polyDvd q (q * q * deriv r) :=
      polyDvd_mul_right (polyDvd_mul_right (polyDvd_refl q) q) _
    exact polyDvd_add h1 h2
  rw [deriv_X_pow_sub_one N hN] at hd
  have hd2 : polyDvd q (X ^ N - 1) := ⟨q * r, by rw [hr, mul_assoc]⟩
  -- Since `X * (N * X^(N-1)) - N * (X^N - 1) = N`, `q ∣ C N`.
  have hdN : polyDvd q (C (N : Rat)) := by
    have hid : X * smul (N : Rat) (X ^ (N - 1)) - smul (N : Rat) (X ^ N - 1) = C (N : Rat) := by
      rw [← C_mul, ← C_mul, ← mul_assoc, mul_comm X (C (N : Rat)), mul_assoc,
          mul_comm X (X ^ (N - 1))]
      have hxp : X ^ (N - 1) * X = X ^ N := by
        have : N = (N - 1) + 1 := by omega
        conv => rhs; rw [this]
        rfl
      rw [hxp, mul_sub, mul_one]
      apply ext; intro k; simp; grind
    rw [← hid]
    exact polyDvd_sub (polyDvd_mul_left hd X) (by rw [← C_mul]; exact polyDvd_mul_left hd2 (C (N : Rat)))
  have hCN : C (N : Rat) ≠ 0 := by
    intro h0
    have := congrArg (fun p => p.coeff 0) h0
    simp only [C_coeff, ite_true, zero_coeff] at this
    exact rat_natCast_ne_zero (by omega) this
  have hle := polyDvd_deg_le hCN hdN
  have hCN_deg : (C (N : Rat)).deg = 0 := C_deg (N : Rat)
  omega

def IsIrreducible (q : RatPoly) : Prop :=
  0 < q.deg ∧ ∀ a b : RatPoly, q = a * b → a.deg = 0 ∨ b.deg = 0

theorem exists_irred_factor (p : RatPoly) (hp : 0 < p.deg) :
    ∃ q : RatPoly, IsIrreducible q ∧ polyDvd q p := by
  have go : ∀ d : Nat, ∀ p : RatPoly, p.deg = d → 0 < d →
      ∃ q : RatPoly, IsIrreducible q ∧ polyDvd q p := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro p hdeg hdpos
      by_cases hirr : IsIrreducible p
      · exact ⟨p, hirr, polyDvd_refl p⟩
      · unfold IsIrreducible at hirr
        have hfact : ∃ a b : RatPoly, p = a * b ∧ 0 < a.deg ∧ 0 < b.deg :=
          Classical.byContradiction fun hno => hirr ⟨by omega, fun a b hab =>
            Classical.byContradiction fun hnot => hno ⟨a, b, hab, by omega, by omega⟩⟩
        obtain ⟨a, b, hab, ha_pos, hb_pos⟩ := hfact
        have hp_ne : p ≠ 0 := by
          intro hp0; rw [hp0, zero_deg'] at hdeg; omega
        have ha_ne : a ≠ 0 := fun h0 => hp_ne (by rw [hab, h0, zero_mul])
        have hb_ne : b ≠ 0 := fun h0 => hp_ne (by rw [hab, h0, mul_zero])
        have hsum := (mul_ne_zero_and_deg ha_ne hb_ne).2.1
        rw [← hab, hdeg] at hsum
        obtain ⟨q, hqirr, hqa⟩ := ih a.deg (by omega) a rfl ha_pos
        exact ⟨q, hqirr, polyDvd_trans hqa ⟨b, hab⟩⟩
  exact go p.deg p rfl hp

theorem irred_ne_zero {q : RatPoly} (hq : IsIrreducible q) : q ≠ 0 := by
  intro h0; have := hq.1; rw [h0, zero_deg'] at this; omega

theorem irred_dvd_mul {q a b : RatPoly} (hq : IsIrreducible q) (h : polyDvd q (a * b)) :
    polyDvd q a ∨ polyDvd q b := by
  by_cases ha : polyDvd q a
  · exact Or.inl ha
  · right
    obtain ⟨g, u, v, hgq, hga, hbez, _⟩ := exists_gcd_bezout q a
    obtain ⟨r, hr⟩ := hgq
    rcases hq.2 g r hr with hg0 | hr0
    · have hg_ne : g ≠ 0 := fun hg0' => irred_ne_zero hq (by rw [hr, hg0', zero_mul])
      have hg_len : g.len = 1 := by have := len_eq_deg_succ hg_ne; omega
      have hg_const : g = C g.lead := by
        apply ext; intro k
        by_cases hk : k = 0
        · subst hk; simp [lead, hg_len]
        · simp [hk, g.zero_above k (by omega)]
      have hinv : C g.lead⁻¹ * g = 1 := by
        rw [C_mul]
        apply ext; intro k
        by_cases hk : k = 0
        · subst hk
          have hg0' : g.coeff 0 = g.lead := by unfold lead; rw [hg_len]
          simp only [smul_coeff, one_coeff, ite_true, hg0']
          exact Rat.inv_mul_cancel _ (lead_ne_zero hg_ne)
        · simp [hk, g.zero_above k (by omega)]
      obtain ⟨s, hs⟩ := h
      refine ⟨C g.lead⁻¹ * (u * b + v * s), ?_⟩
      calc
        b = 1 * b := (one_mul b).symm
        _ = (C g.lead⁻¹ * g) * b := by rw [hinv]
        _ = C g.lead⁻¹ * (u * q + v * a) * b := by rw [hbez]
        _ = C g.lead⁻¹ * (u * q * b + v * (a * b)) := by
          rw [mul_assoc, add_mul, mul_assoc v a b]
        _ = C g.lead⁻¹ * (q * (u * b) + q * (v * s)) := by
          rw [hs]; congr 1; congr 1
          · rw [mul_comm u q, mul_assoc]
          · rw [mul_comm v (q * s), mul_assoc q s v, mul_comm s v]
        _ = q * (C g.lead⁻¹ * (u * b + v * s)) := by
          rw [← mul_add, ← mul_assoc, mul_comm (C g.lead⁻¹) q, mul_assoc]
    · exfalso
      have hr_ne : r ≠ 0 := fun hr0' => irred_ne_zero hq (by rw [hr, hr0', mul_zero])
      have hr_len : r.len = 1 := by have := len_eq_deg_succ hr_ne; omega
      have hqg : polyDvd q g := by
        refine ⟨C r.lead⁻¹, ?_⟩
        rw [hr, mul_assoc, mul_comm r (C r.lead⁻¹), C_mul]
        have h1 : smul r.lead⁻¹ r = 1 := by
          apply ext; intro k
          by_cases hk : k = 0
          · subst hk
            have hr0' : r.coeff 0 = r.lead := by unfold lead; rw [hr_len]
            simp only [smul_coeff, one_coeff, ite_true, hr0']
            exact Rat.inv_mul_cancel _ (lead_ne_zero hr_ne)
          · simp [hk, r.zero_above k (by omega)]
        rw [h1, mul_one]
      exact ha (polyDvd_trans hqg hga)

/-! ### Cyclotomic Polynomials and `exists_primitive_irred` -/

/-- `X^d - 1` divides `X^N - 1` whenever `d ∣ N`. -/
theorem X_pow_sub_one_dvd {d N : Nat} (h : d ∣ N) : polyDvd (X ^ d - 1) (X ^ N - 1) := by
  obtain ⟨k, rfl⟩ := h
  induction k with
  | zero => simp [pow_zero, sub_self]; exact polyDvd_zero _
  | succ k ih =>
    have hmul : d * (k + 1) = d * k + d := Nat.mul_succ d k
    rw [hmul, pow_add]
    have hsplit : X ^ (d * k) * X ^ d - 1 = (X ^ (d * k) - 1) * X ^ d + (X ^ d - 1) := by
      rw [sub_mul, one_mul]
      apply ext; intro j; simp; grind
    rw [hsplit]
    exact polyDvd_add (polyDvd_mul_right ih _) (polyDvd_refl _)

theorem X_pow_sub_one_deg {N : Nat} (hN : 0 < N) : (X ^ N - 1).deg = N := by
  have hlen : (X ^ N - 1).len = N + 1 := by
    have htop : (X ^ N - 1).coeff N = 1 := by
      simp only [sub_coeff, X_pow_coeff, one_coeff, ite_true]
      have : N ≠ 0 := by omega
      simp [this]; grind
    apply Nat.le_antisymm
    · apply Classical.byContradiction; intro hgt
      have ht := (X ^ N - 1).tight (by omega)
      simp only [sub_coeff, X_pow_coeff, one_coeff] at ht
      have h1 : (X ^ N - 1).len - 1 ≠ N := by omega
      have h2 : (X ^ N - 1).len - 1 ≠ 0 := by omega
      simp [h1, h2] at ht; grind
    · apply Classical.byContradiction; intro hlt
      have hz := (X ^ N - 1).zero_above N (by omega)
      rw [htop] at hz; exact (by decide : (1 : Rat) ≠ 0) hz
  unfold deg; omega

theorem X_pow_sub_one_ne_zero {N : Nat} (hN : 0 < N) : X ^ N - 1 ≠ 0 := by
  intro h0
  have := congrArg RatPoly.deg h0
  rw [X_pow_sub_one_deg hN, zero_deg'] at this; omega

/-- Product of a list of polynomials. -/
def prodList (l : List RatPoly) : RatPoly :=
  l.foldr (· * ·) 1

@[simp] theorem prodList_nil : prodList [] = 1 := rfl
@[simp] theorem prodList_cons (a : RatPoly) (l : List RatPoly) :
    prodList (a :: l) = a * prodList l := rfl

theorem prodList_ne_zero {l : List RatPoly} (h : ∀ p ∈ l, p ≠ 0) : prodList l ≠ 0 := by
  induction l with
  | nil => exact one_ne_zero
  | cons a l ih =>
    exact (mul_ne_zero_and_deg (h a (by simp)) (ih (fun p hp => h p (by simp [hp])))).1

theorem prodList_deg {l : List RatPoly} (h : ∀ p ∈ l, p ≠ 0) :
    (prodList l).deg = (l.map RatPoly.deg).foldr (· + ·) 0 := by
  induction l with
  | nil =>
    simp only [prodList_nil, List.map_nil, List.foldr_nil]
    exact one_deg
  | cons a l ih =>
    have ha := h a (by simp)
    have hl : prodList l ≠ 0 := prodList_ne_zero (fun p hp => h p (List.mem_cons_of_mem a hp))
    simp only [prodList_cons, List.map_cons, List.foldr_cons]
    rw [(mul_ne_zero_and_deg ha hl).2.1, ih (fun p hp => h p (List.mem_cons_of_mem a hp))]

theorem prodList_dvd_of_mem {l : List RatPoly} {p : RatPoly} (hp : p ∈ l) :
    polyDvd p (prodList l) := by
  induction l with
  | nil => cases hp
  | cons a l ih =>
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact ⟨prodList l, rfl⟩
    · exact polyDvd_mul_left (ih hp') a

theorem irred_dvd_prodList {q : RatPoly} (hq : IsIrreducible q) {l : List RatPoly}
    (h : polyDvd q (prodList l)) : ∃ p ∈ l, polyDvd q p := by
  induction l with
  | nil =>
    exfalso
    have hle := polyDvd_deg_le one_ne_zero h
    have h1 : one.deg = 0 := one_deg
    have := hq.1; omega
  | cons a l ih =>
    rcases irred_dvd_mul hq h with hqa | hql
    · exact ⟨a, by simp, hqa⟩
    · obtain ⟨p, hp, hqp⟩ := ih hql
      exact ⟨p, by simp [hp], hqp⟩

/-- Complete irreducible factorization of any nonzero polynomial. -/
theorem exists_irred_factorization (p : RatPoly) (hp : p ≠ 0) :
    ∃ (c : Rat) (fs : List RatPoly), c ≠ 0 ∧ (∀ q ∈ fs, IsIrreducible q) ∧
      p = smul c (prodList fs) := by
  have go : ∀ d : Nat, ∀ p : RatPoly, p ≠ 0 → p.deg = d →
      ∃ (c : Rat) (fs : List RatPoly), c ≠ 0 ∧ (∀ q ∈ fs, IsIrreducible q) ∧
        p = smul c (prodList fs) := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro p hp hdeg
      by_cases hd0 : d = 0
      · subst hd0
        have hlen : p.len = 1 := by have := len_eq_deg_succ hp; omega
        refine ⟨p.lead, [], lead_ne_zero hp, (fun _ h => by cases h), ?_⟩
        rw [prodList_nil]
        apply ext; intro k
        by_cases hk : k = 0
        · subst hk; simp [lead, hlen]
        · simp [hk, p.zero_above k (by omega)]
      · obtain ⟨q, hqirr, ⟨r, hr⟩⟩ := exists_irred_factor p (by omega)
        have hqne := irred_ne_zero hqirr
        have hrne : r ≠ 0 := fun h0 => hp (by rw [hr, h0, mul_zero])
        have hsum := (mul_ne_zero_and_deg hqne hrne).2.1
        rw [← hr, hdeg] at hsum
        have hqpos := hqirr.1
        obtain ⟨c, fs, hcne, hfs, hreq⟩ := ih r.deg (by omega) r hrne rfl
        refine ⟨c, q :: fs, hcne, (fun s hs => by
          rcases List.mem_cons.mp hs with rfl | hs'
          · exact hqirr
          · exact hfs s hs'), ?_⟩
        rw [prodList_cons, ← C_mul, ← mul_assoc, mul_comm (C c) q, mul_assoc, C_mul, ← hreq, hr]
  exact go p.deg p hp rfl

/-- If `q` is irreducible and `q ∣ X^a - 1` and `q ∣ X^b - 1`, then `q ∣ X^(gcd a b) - 1`. -/
theorem irred_dvd_X_pow_sub_one_gcd {q : RatPoly} (hq : IsIrreducible q) {a b : Nat}
    (ha : polyDvd q (X ^ a - 1)) (hb : polyDvd q (X ^ b - 1)) :
    polyDvd q (X ^ (Nat.gcd a b) - 1) := by
  have go : ∀ s : Nat, ∀ a b : Nat, a + b ≤ s →
      polyDvd q (X ^ a - 1) → polyDvd q (X ^ b - 1) → polyDvd q (X ^ (Nat.gcd a b) - 1) := by
    intro s
    induction s with
    | zero =>
      intro a b hab _ _
      have ha0 : a = 0 := by omega
      have hb0 : b = 0 := by omega
      subst ha0; subst hb0; simp [pow_zero, sub_self]; exact polyDvd_zero q
    | succ s ih =>
      intro a b hab ha hb
      by_cases hb0 : b = 0
      · subst hb0; simpa using ha
      · by_cases ha0 : a = 0
        · subst ha0; simpa using hb
        · by_cases hle : b ≤ a
          · have hsplit : X ^ a - 1 = (X ^ (a - b) - 1) * X ^ b + (X ^ b - 1) := by
              rw [sub_mul, one_mul, ← pow_add]
              have : a - b + b = a := Nat.sub_add_cancel hle
              rw [this]; apply ext; intro k; simp; grind
            have hmul : polyDvd q ((X ^ (a - b) - 1) * X ^ b) := by
              have : (X ^ (a - b) - 1) * X ^ b = (X ^ a - 1) - (X ^ b - 1) := by
                rw [hsplit]; apply ext; intro k; simp; grind
              rw [this]; exact polyDvd_sub ha hb
            have hnotX : ¬polyDvd q (X ^ b) := by
              intro hX
              have h1 : polyDvd q 1 := by
                have : (1 : RatPoly) = X ^ b - (X ^ b - 1) := by apply ext; intro k; simp; grind
                rw [this]; exact polyDvd_sub hX hb
              have hle1 := polyDvd_deg_le one_ne_zero h1
              have h1deg : one.deg = 0 := one_deg
              have := hq.1; omega
            have hsub : polyDvd q (X ^ (a - b) - 1) := by
              rcases irred_dvd_mul hq hmul with h1 | h2
              · exact h1
              · exact (hnotX h2).elim
            have hgcd : Nat.gcd a b = Nat.gcd (a - b) b := (Nat.gcd_sub_self_left hle).symm
            rw [hgcd]
            exact ih (a - b) b (by omega) hsub hb
          · rw [Nat.gcd_comm]
            have hle' : a ≤ b := by omega
            have hsplit : X ^ b - 1 = (X ^ (b - a) - 1) * X ^ a + (X ^ a - 1) := by
              rw [sub_mul, one_mul, ← pow_add]
              have : b - a + a = b := Nat.sub_add_cancel hle'
              rw [this]; apply ext; intro k; simp; grind
            have hmul : polyDvd q ((X ^ (b - a) - 1) * X ^ a) := by
              have : (X ^ (b - a) - 1) * X ^ a = (X ^ b - 1) - (X ^ a - 1) := by
                rw [hsplit]; apply ext; intro k; simp; grind
              rw [this]; exact polyDvd_sub hb ha
            have hnotX : ¬polyDvd q (X ^ a) := by
              intro hX
              have h1 : polyDvd q 1 := by
                have : (1 : RatPoly) = X ^ a - (X ^ a - 1) := by apply ext; intro k; simp; grind
                rw [this]; exact polyDvd_sub hX ha
              have hle1 := polyDvd_deg_le one_ne_zero h1
              have h1deg : one.deg = 0 := one_deg
              have := hq.1; omega
            have hsub : polyDvd q (X ^ (b - a) - 1) := by
              rcases irred_dvd_mul hq hmul with h1 | h2
              · exact h1
              · exact (hnotX h2).elim
            have hgcd : Nat.gcd b a = Nat.gcd (b - a) a := (Nat.gcd_sub_self_left hle').symm
            rw [hgcd]
            exact ih (b - a) a (by omega) hsub ha
  exact go (a + b) a b (Nat.le_refl _) ha hb

/-- Euler's totient function `φ(N)` and the divisor sum identity `∑_{d ∣ N} φ(d) = N`. -/
def eulerPhi (n : Nat) : Nat :=
  ((List.range n).filter fun k => Nat.gcd k n == 1).length

theorem eulerPhi_pos {n : Nat} (hn : 0 < n) : 0 < eulerPhi n := by
  unfold eulerPhi
  by_cases hn1 : n = 1
  · subst hn1; decide
  · have hmem : 1 ∈ (List.range n).filter (fun k => Nat.gcd k n == 1) := by
      rw [List.mem_filter, List.mem_range]
      exact ⟨by omega, by simp⟩
    exact List.length_pos_of_mem hmem

theorem sum_eulerPhi_divisors (N : Nat) (hN : 0 < N) :
    (((List.range (N + 1)).filter fun d => 0 < d && N % d == 0).map eulerPhi).foldr (· + ·) 0 = N := by
  -- Partition `List.range N` by `d = N / Nat.gcd k N` (which divides `N` and `0 < d`).
  let divs := (List.range (N + 1)).filter fun d => 0 < d && N % d == 0
  have hpart : ∀ d ∈ divs,
      ((List.range N).filter fun m => N / Nat.gcd m N == d).length = eulerPhi d := by
    intro d hd
    rw [List.mem_filter, List.mem_range] at hd
    have hd_pos : 0 < d := by revert hd; grind
    have hd_dvd : d ∣ N := Nat.dvd_of_mod_eq_zero (by revert hd; grind)
    let g := N / d
    have hg_pos : 0 < g := Nat.div_pos (Nat.le_of_dvd hN hd_dvd) hd_pos
    have hdg : d * g = N := Nat.mul_div_cancel' hd_dvd
    -- Bijection `k ↦ k * g` from `{k < d | gcd k d = 1}` to `{m < N | N / gcd m N = d}`.
    let A := (List.range d).filter fun k => Nat.gcd k d == 1
    let B := (List.range N).filter fun m => N / Nat.gcd m N == d
    have hperm : (A.map (· * g)).Perm B := by
      apply (List.perm_ext_iff_of_nodup ?_ ((List.nodup_range).filter _)).mpr
      · intro m
        constructor
        · intro hm
          obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hm
          rw [List.mem_filter, List.mem_range] at hk
          have hgcd1 : Nat.gcd k d = 1 := by revert hk; grind
          rw [List.mem_filter, List.mem_range]
          refine ⟨?_, ?_⟩
          · calc k * g < d * g := Nat.mul_lt_mul_of_pos_right hk.1 hg_pos
              _ = N := hdg
          · have hgcd_mg : Nat.gcd (k * g) N = g := by
              rw [← hdg, Nat.gcd_mul_right, hgcd1, Nat.one_mul]
            rw [hgcd_mg]
            have hdiv : N / g = d := by
              rw [← hdg, Nat.mul_div_cancel d hg_pos]
            simp [hdiv]
        · intro hm
          rw [List.mem_filter, List.mem_range] at hm
          have hdiv_eq : N / Nat.gcd m N = d := by revert hm; grind
          have hgcd_dvd : Nat.gcd m N ∣ N := Nat.gcd_dvd_right m N
          have hgcd_pos : 0 < Nat.gcd m N := Nat.pos_of_ne_zero (fun h0 => by
            have := Nat.eq_zero_of_zero_dvd (h0 ▸ hgcd_dvd); omega)
          have hgcd_eq : Nat.gcd m N = g := by
            have h1 : Nat.gcd m N * d = N := by
              rw [← hdiv_eq]; exact Nat.mul_div_cancel' hgcd_dvd
            have h2 : Nat.gcd m N * d = g * d := by rw [h1, ← hdg, Nat.mul_comm]
            exact Nat.eq_of_mul_eq_mul_right hd_pos h2
          have hg_dvd_m : g ∣ m := hgcd_eq ▸ Nat.gcd_dvd_left m N
          let k := m / g
          have hkg : k * g = m := by rw [Nat.mul_comm]; exact Nat.mul_div_cancel' hg_dvd_m
          refine List.mem_map.mpr ⟨k, ?_, hkg⟩
          rw [List.mem_filter, List.mem_range]
          refine ⟨?_, ?_⟩
          · apply Classical.byContradiction; intro hge
            have : d * g ≤ k * g := Nat.mul_le_mul_right g (by omega)
            rw [hdg, hkg] at this; omega
          · have h1 : Nat.gcd k d * g = g := by
              rw [← Nat.gcd_mul_right, hkg, hdg, hgcd_eq]
            have h2 : Nat.gcd k d * g = 1 * g := by rw [Nat.one_mul]; exact h1
            have := Nat.eq_of_mul_eq_mul_right hg_pos h2
            simp [this]
      · exact nodup_map_on ((List.nodup_range).filter _) (fun x _ y _ heq =>
          Nat.eq_of_mul_eq_mul_right hg_pos heq)
    simpa [A, B, eulerPhi] using hperm.length_eq.symm
  -- Now sum the sizes of the fibers over `d ∈ divs`, which equals `(List.range N).length = N`.
  have hsum_eq : (divs.map eulerPhi).foldr (· + ·) 0 =
      (divs.map fun d => ((List.range N).filter fun m => N / Nat.gcd m N == d).length).foldr (· + ·) 0 := by
    congr 1
    exact List.map_congr_left (fun d hd => (hpart d hd).symm)
  rw [hsum_eq]
  have hfiber : ∀ (ls : List Nat) (ds : List Nat),
      ds.Nodup → (∀ m ∈ ls, N / Nat.gcd m N ∈ ds) →
      (ds.map fun d => (ls.filter fun m => N / Nat.gcd m N == d).length).foldr (· + ·) 0 = ls.length := by
    intro ls
    induction ls with
    | nil =>
      intro ds _ _
      induction ds with
      | nil => rfl
      | cons d ds ihd =>
        simp only [List.map_cons, List.foldr_cons, List.filter_nil, List.length_nil]
        have := ihd (List.nodup_cons.mp (by assumption)).2 (fun _ hm => by cases hm)
        simpa using this
    | cons a ls ih =>
      intro ds hnd hmem
      have ha : N / Nat.gcd a N ∈ ds := hmem a (by simp)
      have hrest := ih ds hnd (fun m hm => hmem m (by simp [hm]))
      have hinc2 : ∀ (ds' : List Nat), ds'.Nodup →
          (ds'.map fun d => ((a :: ls).filter fun m => N / Nat.gcd m N == d).length).foldr (· + ·) 0 =
          (ds'.map fun d => (ls.filter fun m => N / Nat.gcd m N == d).length).foldr (· + ·) 0 +
          (if N / Nat.gcd a N ∈ ds' then 1 else 0) := by
        intro ds' hnd'
        induction ds' with
        | nil => simp
        | cons d ds' ihd =>
          obtain ⟨hdn, hnd''⟩ := List.nodup_cons.mp hnd'
          simp only [List.map_cons, List.foldr_cons]
          rw [ihd hnd'']
          by_cases had : N / Nat.gcd a N = d
          · have hnot : N / Nat.gcd a N ∉ ds' := fun hm => hdn (had ▸ hm)
            have hmemc : N / Nat.gcd a N ∈ d :: ds' := List.mem_cons.mpr (Or.inl had)
            rw [if_pos hmemc, if_neg hnot]
            simp [had]; omega
          · have hfilt : ((a :: ls).filter fun m => N / Nat.gcd m N == d) =
                ls.filter (fun m => N / Nat.gcd m N == d) := by
              simp [had]
            rw [hfilt]
            by_cases hmem' : N / Nat.gcd a N ∈ ds'
            · have hmemc : N / Nat.gcd a N ∈ d :: ds' := List.mem_cons.mpr (Or.inr hmem')
              rw [if_pos hmem', if_pos hmemc]; omega
            · have hmemc : N / Nat.gcd a N ∉ d :: ds' := fun hc => by
                rcases List.mem_cons.mp hc with heq | htail
                · exact had heq
                · exact hmem' htail
              rw [if_neg hmem', if_neg hmemc]; omega
      rw [hinc2 ds hnd, if_pos ha, hrest]; simp
  rw [hfiber (List.range N) divs ((List.nodup_range).filter _) (fun m hm => by
    rw [List.mem_filter, List.mem_range]
    have hgdvd : Nat.gcd m N ∣ N := Nat.gcd_dvd_right m N
    have hgpos : 0 < Nat.gcd m N := Nat.pos_of_ne_zero (fun h0 => by
      have := Nat.eq_zero_of_zero_dvd (h0 ▸ hgdvd); omega)
    have hdpos : 0 < N / Nat.gcd m N := Nat.div_pos (Nat.le_of_dvd hN hgdvd) hgpos
    have hdle : N / Nat.gcd m N ≤ N := Nat.div_le_self N _
    have hddvd : (N / Nat.gcd m N) ∣ N := Nat.div_dvd_of_dvd hgdvd
    refine ⟨by omega, ?_⟩
    have hmod : N % (N / Nat.gcd m N) = 0 := Nat.mod_eq_zero_of_dvd hddvd
    simp [hdpos, hmod])]
  exact List.length_range

/-- For every `N > 0`, there exists an irreducible polynomial `q` over `Rat` dividing `X^N - 1`
and dividing no `X^d - 1` for `0 < d < N`. -/
theorem exists_primitive_irred (N : Nat) (hN : 0 < N) :
    ∃ q : RatPoly, IsIrreducible q ∧ polyDvd q (X ^ N - 1) ∧
      ∀ d, 0 < d → d < N → ¬polyDvd q (X ^ d - 1) := by
  -- Build the cyclotomic factor by induction on the order. The factors for proper divisors
  -- are pairwise coprime. Their total degree leaves exactly φ(N) for the primitive factor.
  have hcop_of_no_common_irred : ∀ a b : RatPoly, a ≠ 0 → b ≠ 0 →
      (∀ q, IsIrreducible q → ¬(polyDvd q a ∧ polyDvd q b)) →
      ∃ u v, u * a + v * b = 1 := by
    intro a b ha hb hno
    obtain ⟨g, u, v, hga, hgb, hbez, _⟩ := exists_gcd_bezout a b
    have hg_ne : g ≠ 0 := by
      intro hg0; rw [hg0] at hga
      obtain ⟨q, hq⟩ := hga; rw [zero_mul] at hq; exact ha hq
    have hg_deg : g.deg = 0 := by
      apply Classical.byContradiction; intro hpos
      obtain ⟨q, hqirr, hqg⟩ := exists_irred_factor g (by omega)
      exact hno q hqirr ⟨polyDvd_trans hqg hga, polyDvd_trans hqg hgb⟩
    have hg_len : g.len = 1 := by have := len_eq_deg_succ hg_ne; omega
    have hg_const : g = C g.lead := by
      apply ext; intro k
      by_cases hk : k = 0
      · subst hk; simp [lead, hg_len]
      · simp [hk, g.zero_above k (by omega)]
    refine ⟨C g.lead⁻¹ * u, C g.lead⁻¹ * v, ?_⟩
    rw [mul_assoc, mul_assoc, ← mul_add, hbez, C_mul]
    apply ext; intro k
    by_cases hk : k = 0
    · subst hk
      have hg0 : g.coeff 0 = g.lead := by unfold lead; rw [hg_len]
      simp only [smul_coeff, one_coeff, ite_true, hg0]
      exact Rat.inv_mul_cancel _ (lead_ne_zero hg_ne)
    · simp [hk, g.zero_above k (by omega)]
  have hmain : ∀ m : Nat, 0 < m →
      ∃ P : RatPoly, P ≠ 0 ∧ polyDvd P (X ^ m - 1) ∧ P.deg = eulerPhi m ∧
        (∀ q, IsIrreducible q →
          (polyDvd q P ↔ polyDvd q (X ^ m - 1) ∧ ∀ d, 0 < d → d < m → ¬polyDvd q (X ^ d - 1))) := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm
      let propDivs := (List.range m).filter fun d => 0 < d && m % d == 0
      have hprop_spec : ∀ d ∈ propDivs, 0 < d ∧ d < m ∧ d ∣ m := by
        intro d hd
        rw [List.mem_filter, List.mem_range] at hd
        exact ⟨by revert hd; grind, hd.1, Nat.dvd_of_mod_eq_zero (by revert hd; grind)⟩
      -- Choose `P_d` for each `d ∈ propDivs`
      let getP (d : Nat) : RatPoly :=
        if h : 0 < d ∧ d < m then Classical.choose (ih d h.2 h.1) else 1
      have hgetP : ∀ d, 0 < d → d < m →
          getP d ≠ 0 ∧ polyDvd (getP d) (X ^ d - 1) ∧ (getP d).deg = eulerPhi d ∧
          (∀ q, IsIrreducible q →
            (polyDvd q (getP d) ↔ polyDvd q (X ^ d - 1) ∧ ∀ e, 0 < e → e < d → ¬polyDvd q (X ^ e - 1))) := by
        intro d hd1 hd2
        have : getP d = Classical.choose (ih d hd2 hd1) := dif_pos ⟨hd1, hd2⟩
        rw [this]; exact Classical.choose_spec (ih d hd2 hd1)
      let Q := prodList (propDivs.map getP)
      have hQ_ne : Q ≠ 0 := prodList_ne_zero (fun p hp => by
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hp
        have ⟨hd1, hd2, _⟩ := hprop_spec d hd
        exact (hgetP d hd1 hd2).1)
      -- Prove `Q ∣ X^m - 1` by induction on any nodup sublist `ds` of `propDivs`
      have hQ_dvd_go : ∀ ds : List Nat, ds.Nodup → (∀ d ∈ ds, d ∈ propDivs) →
          polyDvd (prodList (ds.map getP)) (X ^ m - 1) := by
        intro ds hnd hsub
        induction ds with
        | nil => exact ⟨X ^ m - 1, (one_mul _).symm⟩
        | cons d ds ihds =>
          obtain ⟨hdn, hnd'⟩ := List.nodup_cons.mp hnd
          have ⟨hd1, hd2, hddvd⟩ := hprop_spec d (hsub d (by simp))
          have h1 : polyDvd (getP d) (X ^ m - 1) :=
            polyDvd_trans (hgetP d hd1 hd2).2.1 (X_pow_sub_one_dvd hddvd)
          have h2 : polyDvd (prodList (ds.map getP)) (X ^ m - 1) :=
            ihds hnd' (fun e he => hsub e (by simp [he]))
          have hne1 : getP d ≠ 0 := (hgetP d hd1 hd2).1
          have hne2 : prodList (ds.map getP) ≠ 0 := prodList_ne_zero (fun p hp => by
            obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
            have ⟨he1, he2, _⟩ := hprop_spec e (hsub e (by simp [he]))
            exact (hgetP e he1 he2).1)
          have hcop := hcop_of_no_common_irred (getP d) (prodList (ds.map getP)) hne1 hne2 (fun q hq ⟨hq1, hq2⟩ => by
            obtain ⟨p, hp, hqp⟩ := irred_dvd_prodList hq hq2
            obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
            have ⟨he1, he2, _⟩ := hprop_spec e (hsub e (by simp [he]))
            have hne : d ≠ e := fun hde => hdn (hde ▸ he)
            have hd_iff := (hgetP d hd1 hd2).2.2.2 q hq
            have he_iff := (hgetP e he1 he2).2.2.2 q hq
            by_cases hlt : d < e
            · exact (he_iff.mp hqp).2 d hd1 hlt (hd_iff.mp hq1).1
            · exact (hd_iff.mp hq1).2 e he1 (by omega) (he_iff.mp hqp).1)
          rw [List.map_cons, prodList_cons]
          exact coprime_mul_dvd hcop h1 h2
      have hQ_dvd : polyDvd Q (X ^ m - 1) := hQ_dvd_go propDivs ((List.nodup_range).filter _) (fun _ h => h)
      obtain ⟨P, hPeq⟩ := hQ_dvd
      have hP_ne : P ≠ 0 := fun h0 => X_pow_sub_one_ne_zero hm (by rw [hPeq, h0, mul_zero])
      have hQ_deg : Q.deg = (propDivs.map eulerPhi).foldr (· + ·) 0 := by
        rw [prodList_deg (fun p hp => by
          obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hp
          have ⟨hd1, hd2, _⟩ := hprop_spec d hd
          exact (hgetP d hd1 hd2).1)]
        congr 1
        rw [List.map_map]
        exact List.map_congr_left (fun d hd => by
          have ⟨hd1, hd2, _⟩ := hprop_spec d hd
          exact (hgetP d hd1 hd2).2.2.1)
      have hsum_all := sum_eulerPhi_divisors m hm
      have hdivs_split : ((List.range (m + 1)).filter fun d => 0 < d && m % d == 0) =
          propDivs ++ [m] := by
        rw [List.range_succ, List.filter_append]
        simp [propDivs, hm]
      rw [hdivs_split, List.map_append, List.map_cons, List.map_nil] at hsum_all
      have hfold_app : ∀ (l : List Nat) (x : Nat), (l ++ [x]).foldr (· + ·) 0 = l.foldr (· + ·) 0 + x := by
        intro l x; induction l with | nil => simp | cons a l ih => simp [ih]; omega
      rw [hfold_app] at hsum_all
      have hP_deg : P.deg = eulerPhi m := by
        have hmul_deg := (mul_ne_zero_and_deg hQ_ne hP_ne).2.1
        rw [← hPeq, X_pow_sub_one_deg hm, hQ_deg] at hmul_deg
        omega
      refine ⟨P, hP_ne, ⟨Q, by rw [mul_comm]; exact hPeq⟩, hP_deg, fun q hq => ?_⟩
      constructor
      · intro hqP
        refine ⟨polyDvd_trans hqP ⟨Q, by rw [mul_comm]; exact hPeq⟩, fun d hd1 hd2 hqd => ?_⟩
        -- Let `e = gcd d m`: `0 < e < m`, `e ∣ m`, `q ∣ X^e - 1`
        let e := Nat.gcd d m
        have he_dvd : e ∣ m := Nat.gcd_dvd_right d m
        have he_pos : 0 < e := Nat.pos_of_ne_zero (fun h0 => by
          have := Nat.eq_zero_of_zero_dvd (h0 ▸ he_dvd); omega)
        have he_lt : e < m := Nat.lt_of_le_of_lt (Nat.le_of_dvd hd1 (Nat.gcd_dvd_left d m)) hd2
        have hqe : polyDvd q (X ^ e - 1) := irred_dvd_X_pow_sub_one_gcd hq hqd
          (polyDvd_trans hqP ⟨Q, by rw [mul_comm]; exact hPeq⟩)
        -- Take minimal `f > 0` with `q ∣ X^f - 1`
        obtain ⟨f, ⟨hfpos, hqf⟩, hfmin⟩ := exists_min_nat (fun k => 0 < k ∧ polyDvd q (X ^ k - 1)) ⟨e, he_pos, hqe⟩
        have hfle : f ≤ e := by
          apply Classical.byContradiction; intro hgt
          exact hfmin e (by omega) ⟨he_pos, hqe⟩
        have hfm : f ∣ m := by
          have hgf := irred_dvd_X_pow_sub_one_gcd hq hqf (polyDvd_trans hqP ⟨Q, by rw [mul_comm]; exact hPeq⟩)
          have hgf_pos : 0 < Nat.gcd f m := Nat.pos_of_ne_zero (fun h0 => by
            have := Nat.eq_zero_of_zero_dvd (h0 ▸ Nat.gcd_dvd_right f m); omega)
          have hgf_le : Nat.gcd f m ≤ f := Nat.le_of_dvd hfpos (Nat.gcd_dvd_left f m)
          have hgf_eq : Nat.gcd f m = f := by
            apply Nat.le_antisymm hgf_le
            apply Classical.byContradiction; intro hlt
            exact hfmin (Nat.gcd f m) (by omega) ⟨hgf_pos, hgf⟩
          rw [← hgf_eq]; exact Nat.gcd_dvd_right f m
        have hfmem : f ∈ propDivs := by
          rw [List.mem_filter, List.mem_range]
          have hmod : m % f = 0 := Nat.mod_eq_zero_of_dvd hfm
          refine ⟨by omega, ?_⟩
          simp [hfpos, hmod]
        have hqPf : polyDvd q (getP f) :=
          ((hgetP f hfpos (by omega)).2.2.2 q hq).mpr ⟨hqf, fun k hk1 hk2 hqk => hfmin k hk2 ⟨hk1, hqk⟩⟩
        have hqQ : polyDvd q Q :=
          polyDvd_trans hqPf (prodList_dvd_of_mem (List.mem_map.mpr ⟨f, hfmem, rfl⟩))
        -- Now `q ∣ Q` AND `q ∣ P`, so `q^2 ∣ Q * P = X^m - 1`, contradicting squarefreeness.
        obtain ⟨q1, hq1⟩ := hqQ
        obtain ⟨q2, hq2⟩ := hqP
        have hsq : polyDvd (q * q) (X ^ m - 1) := by
          refine ⟨q1 * q2, ?_⟩
          rw [hPeq, hq1, hq2]
          calc q * q1 * (q * q2) = q * (q1 * (q * q2)) := mul_assoc q q1 (q * q2)
            _ = q * (q1 * q * q2) := by rw [← mul_assoc q1 q q2]
            _ = q * (q * q1 * q2) := by rw [mul_comm q1 q]
            _ = q * (q * (q1 * q2)) := by rw [mul_assoc q q1 q2]
            _ = q * q * (q1 * q2) := (mul_assoc q q (q1 * q2)).symm
        have hdeg0 := sq_dvd_X_pow_sub_one_deg_zero hm hsq
        have := hq.1; omega
      · rintro ⟨hqm, hno⟩
        rw [hPeq] at hqm
        rcases irred_dvd_mul hq hqm with hqQ | hqP
        · exfalso
          obtain ⟨p, hp, hqp⟩ := irred_dvd_prodList hq hqQ
          obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hp
          have ⟨hd1, hd2, _⟩ := hprop_spec d hd
          exact hno d hd1 hd2 (((hgetP d hd1 hd2).2.2.2 q hq).mp hqp).1
        · exact hqP
  obtain ⟨P, _, hPdvd, hPdeg, hPiff⟩ := hmain N hN
  have hPpos : 0 < P.deg := by rw [hPdeg]; exact eulerPhi_pos hN
  obtain ⟨q, hqirr, hqP⟩ := exists_irred_factor P hPpos
  have ⟨hqN, hqno⟩ := (hPiff q hqirr).mp hqP
  exact ⟨q, hqirr, hqN, hqno⟩

end RatPoly

/-! ### Quotient Field `RatPoly / (q)` and `CyclotomicField N` -/

/-- Elements of the quotient field `RatPoly / (q)` for an irreducible `q`. -/
structure ModPoly (q : RatPoly) where
  rep : RatPoly
  lt_len : rep.len < q.len

namespace ModPoly

variable {q : RatPoly}

noncomputable def reduce (q : RatPoly) (hq : RatPoly.IsIrreducible q) (p : RatPoly) : ModPoly q :=
  ⟨Classical.choose (Classical.choose_spec (RatPoly.divMod_exists p q (RatPoly.irred_ne_zero hq))),
   (Classical.choose_spec (Classical.choose_spec (RatPoly.divMod_exists p q (RatPoly.irred_ne_zero hq)))).2⟩

theorem reduce_spec (q : RatPoly) (hq : RatPoly.IsIrreducible q) (p : RatPoly) :
    RatPoly.polyDvd q (p - (reduce q hq p).rep) := by
  let quo := Classical.choose (RatPoly.divMod_exists p q (RatPoly.irred_ne_zero hq))
  let hspec := Classical.choose_spec (Classical.choose_spec (RatPoly.divMod_exists p q (RatPoly.irred_ne_zero hq)))
  refine ⟨quo, ?_⟩
  have h1 : p = quo * q + (reduce q hq p).rep := hspec.1
  have h2 : p - (reduce q hq p).rep = quo * q := by
    apply RatPoly.ext; intro k
    have hk := congrArg (fun s => s.coeff k) h1
    simp only [RatPoly.add_coeff] at hk
    simp only [RatPoly.sub_coeff]; grind
  rw [h2, RatPoly.mul_comm]

theorem reduce_eq_iff (q : RatPoly) (hq : RatPoly.IsIrreducible q) (a b : RatPoly) :
    reduce q hq a = reduce q hq b ↔ RatPoly.polyDvd q (a - b) := by
  constructor
  · intro heq
    have h1 := reduce_spec q hq a
    have h2 := reduce_spec q hq b
    rw [heq] at h1
    have hsub : a - b = (a - (reduce q hq b).rep) - (b - (reduce q hq b).rep) := by
      apply RatPoly.ext; intro k; simp; grind
    rw [hsub]
    exact RatPoly.polyDvd_sub h1 h2
  · intro hdvd
    have h1 := reduce_spec q hq a
    have h2 := reduce_spec q hq b
    have hdiff : RatPoly.polyDvd q ((reduce q hq a).rep - (reduce q hq b).rep) := by
      have : (reduce q hq a).rep - (reduce q hq b).rep =
          (b - (reduce q hq b).rep) - (a - (reduce q hq a).rep) + (a - b) := by
        apply RatPoly.ext; intro k; simp; grind
      rw [this]
      exact RatPoly.polyDvd_add (RatPoly.polyDvd_sub h2 h1) hdvd
    have h0 : (reduce q hq a).rep - (reduce q hq b).rep = 0 := by
      apply Classical.byContradiction; intro hne
      have hle := RatPoly.polyDvd_deg_le hne hdiff
      have ha_lt := (reduce q hq a).lt_len
      have hb_lt := (reduce q hq b).lt_len
      have hlen_le : ((reduce q hq a).rep - (reduce q hq b).rep).len ≤ max (reduce q hq a).rep.len (reduce q hq b).rep.len :=
        RatPoly.sub_len_le _ _
      have hq_len := RatPoly.len_eq_deg_succ (RatPoly.irred_ne_zero hq)
      have hd_len := RatPoly.len_eq_deg_succ hne
      omega
    have hrep : (reduce q hq a).rep = (reduce q hq b).rep := by
      apply RatPoly.ext; intro k
      have := congrArg (fun r => r.coeff k) h0
      simp only [RatPoly.sub_coeff, RatPoly.zero_coeff] at this; grind
    cases h1' : reduce q hq a; cases h2' : reduce q hq b
    rw [h1', h2'] at hrep; simp only at hrep; subst hrep; rfl

end ModPoly

/-- Ring operations and laws used for a primitive root of order `N > 0`. -/
structure RootField (N : Nat) where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  zeta : Carrier
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_eq_zero : ∀ a b, mul a b = zero → a = zero ∨ b = zero
  one_ne_zero : one ≠ zero
  two_ne_zero : add one one ≠ zero
  pow : Carrier → Nat → Carrier
  pow_zero : ∀ a, pow a 0 = one
  pow_succ : ∀ a k, pow a (k + 1) = mul (pow a k) a
  zeta_pow_N : pow zeta N = one
  zeta_order : ∀ d, 0 < d → d < N → pow zeta d ≠ one

def RootField.negOne {N : Nat} (F : RootField N) : F.Carrier := F.neg F.one

theorem RootField.mul_zero {N : Nat} (F : RootField N) (a : F.Carrier) : F.mul a F.zero = F.zero := by
  have h1 : F.add (F.mul a F.zero) (F.mul a F.zero) = F.mul a F.zero := by
    rw [← F.mul_add, F.zero_add]
  have h2 := congrArg (fun x => F.add x (F.neg (F.mul a F.zero))) h1
  rw [F.add_assoc, F.add_neg, F.add_comm (F.mul a F.zero) F.zero, F.zero_add] at h2
  exact h2

theorem RootField.zero_mul {N : Nat} (F : RootField N) (a : F.Carrier) : F.mul F.zero a = F.zero := by
  rw [F.mul_comm]; exact F.mul_zero a

theorem RootField.mul_one {N : Nat} (F : RootField N) (a : F.Carrier) : F.mul a F.one = a := by
  rw [F.mul_comm]; exact F.one_mul a

theorem RootField.add_zero {N : Nat} (F : RootField N) (a : F.Carrier) : F.add a F.zero = a := by
  rw [F.add_comm]; exact F.zero_add a

theorem RootField.add_mul {N : Nat} (F : RootField N) (a b c : F.Carrier) :
    F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.mul_add, F.mul_comm c a, F.mul_comm c b]

theorem RootField.neg_mul {N : Nat} (F : RootField N) (a b : F.Carrier) :
    F.mul (F.neg a) b = F.neg (F.mul a b) := by
  have h1 : F.add (F.mul a b) (F.mul (F.neg a) b) = F.zero := by
    rw [← F.add_mul, F.add_neg, F.zero_mul]
  have h2 := congrArg (fun x => F.add (F.neg (F.mul a b)) x) h1
  rw [← F.add_assoc, F.add_comm (F.neg (F.mul a b)), F.add_neg, F.zero_add, F.add_zero] at h2
  exact h2

theorem RootField.pow_add {N : Nat} (F : RootField N) (a : F.Carrier) (m n : Nat) :
    F.pow a (m + n) = F.mul (F.pow a m) (F.pow a n) := by
  induction n with
  | zero => rw [Nat.add_zero, F.pow_zero, F.mul_one]
  | succ n ih => rw [Nat.add_succ, F.pow_succ, ih, F.pow_succ, F.mul_assoc]

theorem RootField.pow_mul {N : Nat} (F : RootField N) (a : F.Carrier) (m n : Nat) :
    F.pow a (m * n) = F.pow (F.pow a m) n := by
  induction n with
  | zero => rw [Nat.mul_zero, F.pow_zero, F.pow_zero]
  | succ n ih => rw [Nat.mul_succ, F.pow_add, ih, F.pow_succ]

theorem RootField.zeta_half_eq_negOne {N : Nat} (F : RootField N) (hN : 0 < N) (h2 : 2 ∣ N) :
    F.pow F.zeta (N / 2) = F.negOne := by
  let w := F.pow F.zeta (N / 2)
  have hw2 : F.mul w w = F.one := by
    change F.mul (F.pow F.zeta (N / 2)) (F.pow F.zeta (N / 2)) = F.one
    rw [← F.pow_add]
    have hsum : N / 2 + N / 2 = N := by omega
    rw [hsum, F.zeta_pow_N]
  have hfact : F.mul (F.add w (F.neg F.one)) (F.add w F.one) = F.zero := by
    rw [F.add_mul, F.mul_add, F.mul_add, hw2, F.mul_one, F.neg_mul, F.one_mul, F.neg_mul, F.one_mul]
    have hrearr : F.add (F.add F.one w) (F.add (F.neg w) (F.neg F.one)) =
        F.add (F.add F.one (F.neg F.one)) (F.add w (F.neg w)) := by
      calc
        F.add (F.add F.one w) (F.add (F.neg w) (F.neg F.one))
            = F.add F.one (F.add w (F.add (F.neg w) (F.neg F.one))) := F.add_assoc _ _ _
        _ = F.add F.one (F.add (F.add w (F.neg w)) (F.neg F.one)) := by rw [← F.add_assoc w]
        _ = F.add F.one (F.add (F.neg F.one) (F.add w (F.neg w))) := by rw [F.add_comm (F.add w (F.neg w))]
        _ = F.add (F.add F.one (F.neg F.one)) (F.add w (F.neg w)) := (F.add_assoc _ _ _).symm
    rw [hrearr, F.add_neg, F.add_neg, F.zero_add]
  rcases F.mul_eq_zero _ _ hfact with h1 | h2'
  · exfalso
    have hweq : w = F.one := by
      have := congrArg (fun x => F.add x F.one) h1
      rw [F.add_assoc, F.add_comm (F.neg F.one) F.one, F.add_neg, F.add_zero, F.zero_add] at this
      exact this
    exact F.zeta_order (N / 2) (by omega) (by omega) hweq
  · have := congrArg (fun x => F.add x (F.neg F.one)) h2'
    rw [F.add_assoc, F.add_neg, F.add_zero, F.zero_add] at this
    exact this

/-- Construct a `RootField N` for every `N > 0` via `RatPoly / (q)` with `q` primitive irreducible. -/
noncomputable def mkRootField (N : Nat) (hN : 0 < N) : RootField N :=
  let hspec := Classical.choose_spec (RatPoly.exists_primitive_irred N hN)
  let q := Classical.choose (RatPoly.exists_primitive_irred N hN)
  let hq : RatPoly.IsIrreducible q := hspec.1
  let red := ModPoly.reduce q hq
  let mpow : ModPoly q → Nat → ModPoly q := fun a k => Nat.rec (red 1) (fun _ acc => red (acc.rep * a.rep)) k
  have hred_add : ∀ a b, red (a + b) = red ((red a).rep + (red b).rep) := fun a b => by
    rw [ModPoly.reduce_eq_iff]
    have h1 := ModPoly.reduce_spec q hq a
    have h2 := ModPoly.reduce_spec q hq b
    have : (a + b) - ((red a).rep + (red b).rep) = (a - (red a).rep) + (b - (red b).rep) := by
      apply RatPoly.ext; intro k; simp; grind
    rw [this]; exact RatPoly.polyDvd_add h1 h2
  have hred_mul : ∀ a b, red (a * b) = red ((red a).rep * (red b).rep) := fun a b => by
    rw [ModPoly.reduce_eq_iff]
    have h1 := ModPoly.reduce_spec q hq a
    have h2 := ModPoly.reduce_spec q hq b
    have : a * b - (red a).rep * (red b).rep = (a - (red a).rep) * b + (red a).rep * (b - (red b).rep) := by
      rw [RatPoly.sub_mul, RatPoly.mul_sub]
      apply RatPoly.ext; intro k; simp; grind
    rw [this]
    exact RatPoly.polyDvd_add (RatPoly.polyDvd_mul_right h1 b) (RatPoly.polyDvd_mul_left h2 (red a).rep)
  have hred_self : ∀ a : ModPoly q, red a.rep = a := fun a => by
    have h1 := ModPoly.reduce_spec q hq a.rep
    have h0 : a.rep - (red a.rep).rep = 0 := by
      apply Classical.byContradiction; intro hne
      have hle := RatPoly.polyDvd_deg_le hne h1
      have hlen_le : (a.rep - (red a.rep).rep).len ≤ max a.rep.len (red a.rep).rep.len :=
        RatPoly.sub_len_le _ _
      have ha_lt := a.lt_len
      have hr_lt := (red a.rep).lt_len
      have hq_len := RatPoly.len_eq_deg_succ (RatPoly.irred_ne_zero hq)
      have hd_len := RatPoly.len_eq_deg_succ hne
      omega
    have hrep : (red a.rep).rep = a.rep := by
      apply RatPoly.ext; intro k
      have := congrArg (fun r => r.coeff k) h0
      simp only [RatPoly.sub_coeff, RatPoly.zero_coeff] at this; grind
    cases h : red a.rep; cases a; rw [h] at hrep; simp only at hrep; subst hrep; rfl
  have hmpow : ∀ p k, mpow (red p) k = red (p ^ k) := fun p k => by
    induction k with
    | zero => rfl
    | succ k ih =>
      show red ((mpow (red p) k).rep * (red p).rep) = red (p ^ k * p)
      rw [ih, ← hred_mul]
  { Carrier := ModPoly q
    zero := red 0
    one := red 1
    add := fun a b => red (a.rep + b.rep)
    neg := fun a => red (-a.rep)
    mul := fun a b => red (a.rep * b.rep)
    zeta := red RatPoly.X
    add_comm := fun a b => by rw [RatPoly.add_comm]
    add_assoc := fun a b c => by
      have h1 : red ((red (a.rep + b.rep)).rep + c.rep) = red ((a.rep + b.rep) + c.rep) := by
        rw [hred_add (a.rep + b.rep) c.rep, hred_self c]
      have h2 : red (a.rep + (red (b.rep + c.rep)).rep) = red (a.rep + (b.rep + c.rep)) := by
        rw [hred_add a.rep (b.rep + c.rep), hred_self a]
      rw [h1, h2, RatPoly.add_assoc]
    zero_add := fun a => by
      have h1 : red ((red 0).rep + a.rep) = red (0 + a.rep) := by
        rw [hred_add 0 a.rep, hred_self a]
      rw [h1, RatPoly.zero_add, hred_self]
    add_neg := fun a => by
      have h1 : red (a.rep + (red (-a.rep)).rep) = red (a.rep + -a.rep) := by
        rw [hred_add a.rep (-a.rep), hred_self a]
      rw [h1, RatPoly.add_neg_cancel]
    mul_comm := fun a b => by rw [RatPoly.mul_comm]
    mul_assoc := fun a b c => by
      have h1 : red ((red (a.rep * b.rep)).rep * c.rep) = red ((a.rep * b.rep) * c.rep) := by
        rw [hred_mul (a.rep * b.rep) c.rep, hred_self c]
      have h2 : red (a.rep * (red (b.rep * c.rep)).rep) = red (a.rep * (b.rep * c.rep)) := by
        rw [hred_mul a.rep (b.rep * c.rep), hred_self a]
      rw [h1, h2, RatPoly.mul_assoc]
    one_mul := fun a => by
      have h1 : red ((red 1).rep * a.rep) = red (1 * a.rep) := by
        rw [hred_mul 1 a.rep, hred_self a]
      rw [h1, RatPoly.one_mul, hred_self]
    mul_add := fun a b c => by
      have h1 : red (a.rep * (red (b.rep + c.rep)).rep) = red (a.rep * (b.rep + c.rep)) := by
        rw [hred_mul a.rep (b.rep + c.rep), hred_self]
      have h2 : red ((red (a.rep * b.rep)).rep + (red (a.rep * c.rep)).rep) =
          red (a.rep * b.rep + a.rep * c.rep) := (hred_add _ _).symm
      rw [h1, h2, RatPoly.mul_add]
    mul_eq_zero := fun a b hab => by
      have h0 : RatPoly.polyDvd q (a.rep * b.rep - 0) := (ModPoly.reduce_eq_iff q hq _ _).mp hab
      have hsub0 : a.rep * b.rep - 0 = a.rep * b.rep := by apply RatPoly.ext; intro k; simp; grind
      rw [hsub0] at h0
      rcases RatPoly.irred_dvd_mul hq h0 with ha | hb
      · left; rw [← hred_self a, ModPoly.reduce_eq_iff]
        have : a.rep - 0 = a.rep := by apply RatPoly.ext; intro k; simp; grind
        rw [this]; exact ha
      · right; rw [← hred_self b, ModPoly.reduce_eq_iff]
        have : b.rep - 0 = b.rep := by apply RatPoly.ext; intro k; simp; grind
        rw [this]; exact hb
    one_ne_zero := fun h => by
      have hd := (ModPoly.reduce_eq_iff q hq 1 0).mp h
      have h1 : (1 : RatPoly) - 0 = 1 := by apply RatPoly.ext; intro k; simp; grind
      rw [h1] at hd
      have hle := RatPoly.polyDvd_deg_le RatPoly.one_ne_zero hd
      have h1deg : RatPoly.one.deg = 0 := RatPoly.one_deg
      have := hq.1; omega
    two_ne_zero := fun h => by
      have h2 : red ((red 1).rep + (red 1).rep) = red (RatPoly.C 2) := by
        rw [← hred_add]
        have : (1 : RatPoly) + 1 = RatPoly.C 2 := by
          apply RatPoly.ext; intro k; by_cases hk : k = 0 <;> simp [hk] <;> grind
        rw [this]
      rw [h2] at h
      have hd := (ModPoly.reduce_eq_iff q hq (RatPoly.C 2) 0).mp h
      have hsub : RatPoly.C 2 - 0 = RatPoly.C 2 := by apply RatPoly.ext; intro k; simp; grind
      rw [hsub] at hd
      have hC2 : RatPoly.C 2 ≠ 0 := fun hc => by
        have := congrArg (fun p => p.coeff 0) hc; simp at this
      have hle := RatPoly.polyDvd_deg_le hC2 hd
      have hdeg2 : (RatPoly.C 2).deg = 0 := by
        have : (RatPoly.C 2).len ≤ 1 := RatPoly.ofBound_len_le _ _ _
        unfold RatPoly.deg; omega
      have := hq.1; omega
    pow := mpow
    pow_zero := fun _ => rfl
    pow_succ := fun _ _ => rfl
    zeta_pow_N := by
      rw [hmpow, ModPoly.reduce_eq_iff]
      exact hspec.2.1
    zeta_order := fun d hd1 hd2 heq => by
      rw [hmpow, ModPoly.reduce_eq_iff] at heq
      exact hspec.2.2 d hd1 hd2 heq }

/-! ### Truncated Formal Power Series `FPS m` (for Section 2 Fischer Norm Identity) -/

abbrev FPS (m : Nat) := Fin m → Rat

namespace FPS

def zero (m : Nat) : FPS m := fun _ => 0
def one (m : Nat) : FPS m := fun k => if k.val = 0 then 1 else 0
def add {m : Nat} (f g : FPS m) : FPS m := fun k => f k + g k
def sub {m : Nat} (f g : FPS m) : FPS m := fun k => f k - g k
def neg {m : Nat} (f : FPS m) : FPS m := fun k => -f k
def smul {m : Nat} (c : Rat) (f : FPS m) : FPS m := fun k => c * f k

def mul {m : Nat} (f g : FPS m) : FPS m :=
  fun k => sumFinRat fun i : Fin (k.val + 1) => f ⟨i.val, by omega⟩ * g ⟨k.val - i.val, by omega⟩

def pow {m : Nat} (f : FPS m) : Nat → FPS m
  | 0 => one m
  | n + 1 => mul (pow f n) f

def expFPS (m : Nat) (a : Rat) : FPS m :=
  fun k => a ^ k.val / (factNat k.val : Rat)

theorem add_comm {m : Nat} (f g : FPS m) : add f g = add g f := by
  funext k; simp [add]; grind
theorem add_assoc {m : Nat} (f g h : FPS m) : add (add f g) h = add f (add g h) := by
  funext k; simp [add]; grind
theorem zero_add {m : Nat} (f : FPS m) : add (zero m) f = f := by
  funext k; simp [add, zero]; grind
theorem mul_one {m : Nat} (f : FPS m) : mul f (one m) = f := by
  funext k; unfold mul one
  rw [sumFinRat_congr (g := fun i : Fin (k.val + 1) => if i = Fin.last k.val then f k else 0) (fun i => by
    by_cases h : i = Fin.last k.val
    · subst h; simp [Fin.last]
    · have hne : k.val - i.val ≠ 0 := by have : i.val ≠ k.val := fun hv => h (Fin.ext hv); omega
      simp [h, hne])]
  rw [sumFinRat_single]

theorem mul_add {m : Nat} (f g h : FPS m) : mul f (add g h) = add (mul f g) (mul f h) := by
  funext k; unfold mul add; rw [← sumFinRat_add]; apply sumFinRat_congr; intro i; grind

theorem add_mul {m : Nat} (f g h : FPS m) : mul (add f g) h = add (mul f h) (mul g h) := by
  funext k; unfold mul add; rw [← sumFinRat_add]; apply sumFinRat_congr; intro i; grind

theorem smul_mul_left {m : Nat} (c : Rat) (f g : FPS m) : mul (smul c f) g = smul c (mul f g) := by
  funext k; unfold mul smul; rw [← sumFinRat_mul_left]; apply sumFinRat_congr; intro i; grind

theorem smul_mul_right {m : Nat} (c : Rat) (f g : FPS m) : mul f (smul c g) = smul c (mul f g) := by
  funext k; unfold mul smul; rw [← sumFinRat_mul_left]; apply sumFinRat_congr; intro i; grind

theorem expFPS_mul (m : Nat) (a b : Rat) : mul (expFPS m a) (expFPS m b) = expFPS m (a + b) := by
  funext k
  unfold mul expFPS
  rw [rat_pow_add a b k.val, Rat.div_def, ← sumFinRat_mul_right]
  apply sumFinRat_congr; intro i
  have hbf := congrArg (fun t : Nat => (t : Rat)) (binomNat_fact k.val i.val (by omega))
  rw [Rat.natCast_mul, Rat.natCast_mul] at hbf
  have hfi : (factNat i.val : Rat) ≠ 0 := rat_natCast_ne_zero (Nat.ne_of_gt (factNat_pos i.val))
  have hfki : (factNat (k.val - i.val) : Rat) ≠ 0 := rat_natCast_ne_zero (Nat.ne_of_gt (factNat_pos (k.val - i.val)))
  have hfk : (factNat k.val : Rat) ≠ 0 := rat_natCast_ne_zero (Nat.ne_of_gt (factNat_pos k.val))
  have hratio : (binomNat k.val i.val : Rat) * (factNat k.val : Rat)⁻¹ =
      (factNat i.val : Rat)⁻¹ * (factNat (k.val - i.val) : Rat)⁻¹ := by
    have hmul : (binomNat k.val i.val : Rat) * (factNat i.val : Rat) * (factNat (k.val - i.val) : Rat) =
        (factNat k.val : Rat) := by rw [← hbf]; grind
    have h1 := congrArg (· * (factNat k.val : Rat)⁻¹) hmul
    rw [Rat.mul_inv_cancel _ hfk] at h1
    have h2 := congrArg (· * (factNat i.val : Rat)⁻¹ * (factNat (k.val - i.val) : Rat)⁻¹) h1
    have hlhs : (binomNat k.val i.val : Rat) * (factNat i.val : Rat) * (factNat (k.val - i.val) : Rat) *
        (factNat k.val : Rat)⁻¹ * (factNat i.val : Rat)⁻¹ * (factNat (k.val - i.val) : Rat)⁻¹ =
        (binomNat k.val i.val : Rat) * (factNat k.val : Rat)⁻¹ := by
      calc
        _ = (binomNat k.val i.val : Rat) * (factNat k.val : Rat)⁻¹ *
            ((factNat i.val : Rat) * (factNat i.val : Rat)⁻¹) *
            ((factNat (k.val - i.val) : Rat) * (factNat (k.val - i.val) : Rat)⁻¹) := by grind
        _ = (binomNat k.val i.val : Rat) * (factNat k.val : Rat)⁻¹ := by
          rw [Rat.mul_inv_cancel _ hfi, Rat.mul_inv_cancel _ hfki]; grind
    rw [hlhs] at h2
    grind
  rw [Rat.div_def, Rat.div_def]
  calc
    a ^ i.val * (factNat i.val : Rat)⁻¹ * (b ^ (k.val - i.val) * (factNat (k.val - i.val) : Rat)⁻¹)
        = a ^ i.val * b ^ (k.val - i.val) * ((factNat i.val : Rat)⁻¹ * (factNat (k.val - i.val) : Rat)⁻¹) := by grind
    _ = a ^ i.val * b ^ (k.val - i.val) * ((binomNat k.val i.val : Rat) * (factNat k.val : Rat)⁻¹) := by rw [hratio]
    _ = (binomNat k.val i.val : Rat) * a ^ i.val * b ^ (k.val - i.val) * (factNat k.val : Rat)⁻¹ := by grind

theorem expFPS_pow (m : Nat) (a : Rat) (n : Nat) : pow (expFPS m a) n = expFPS m ((n : Rat) * a) := by
  induction n with
  | zero =>
    funext k; unfold pow one expFPS
    by_cases hk : k.val = 0
    · simp [hk, factNat]; grind
    · simp only [hk, ite_false]
      have h0 : ((0 : Nat) : Rat) * a = 0 := by grind
      rw [h0]
      have hpow0 : (0 : Rat) ^ k.val = 0 := by
        cases hkv : k.val with
        | zero => omega
        | succ t => rw [Rat.pow_succ]; grind
      rw [hpow0]; grind
  | succ n ih =>
    rw [pow, ih, expFPS_mul]
    congr 1
    have : ((n + 1 : Nat) : Rat) = (n : Rat) + 1 := by rw [Rat.natCast_add]; rfl
    rw [this]; grind

theorem neg_pow_mul_expFPS (m : Nat) (p q : Nat) :
    mul (pow (neg (expFPS m (-1))) p) (pow (expFPS m 1) q) =
    smul ((-1 : Rat) ^ p) (expFPS m ((q : Rat) - (p : Rat))) := by
  have hneg : ∀ k, pow (neg (expFPS m (-1))) k = smul ((-1 : Rat) ^ k) (pow (expFPS m (-1)) k) := by
    intro k; induction k with
    | zero =>
      funext j; simp [pow, smul, one]
    | succ k ih =>
      rw [pow, ih, smul_mul_left]
      have hneg1 : neg (expFPS m (-1)) = smul (-1) (expFPS m (-1)) := by
        funext j; simp [neg, smul]; grind
      rw [hneg1, smul_mul_right]
      funext j; simp only [smul, pow, Rat.pow_succ]; grind
  rw [hneg p, smul_mul_left, expFPS_pow, expFPS_pow, expFPS_mul]
  congr 2; grind

theorem pow_zero_coeff {m : Nat} (f : FPS m) (hm : 0 < m) (n : Nat) :
    pow f n ⟨0, hm⟩ = (f ⟨0, hm⟩) ^ n := by
  induction n with
  | zero => simp [pow, one]
  | succ n ih =>
    simp only [pow, mul]
    rw [sumFinRat_succ]
    have h0 : sumFinRat (fun i : Fin 0 => pow f n ⟨i.succ.val, by omega⟩ * f ⟨0 - i.succ.val, by omega⟩) = 0 := rfl
    rw [h0]
    have hfin : (⟨(0 : Fin 1).val, by omega⟩ : Fin m) = ⟨0, hm⟩ := Fin.ext rfl
    have hfin2 : (⟨0 - (0 : Fin 1).val, by omega⟩ : Fin m) = ⟨0, hm⟩ := Fin.ext rfl
    rw [hfin, hfin2, ih, Rat.pow_succ]; grind

theorem pow_vanish_below {m : Nat} (g : FPS m) (hm : 0 < m) (hg0 : g ⟨0, hm⟩ = 0) :
    ∀ n : Nat, ∀ k : Fin m, k.val < n → pow g n k = 0 := by
  intro n
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    intro k hk
    simp only [pow, mul]
    apply sumFinRat_zero; intro i
    by_cases hi : i.val < n
    · rw [ih ⟨i.val, by omega⟩ hi]; grind
    · have hsub : k.val - i.val = 0 := by omega
      have hfin : (⟨k.val - i.val, by omega⟩ : Fin m) = ⟨0, hm⟩ := Fin.ext hsub
      rw [hfin, hg0]; grind

theorem pow_leading_coeff {m : Nat} (g : FPS m) (hm : 1 < m) (hg0 : g ⟨0, by omega⟩ = 0) :
    ∀ n : Nat, ∀ hn : n < m, pow g n ⟨n, hn⟩ = (g ⟨1, hm⟩) ^ n := by
  intro n
  induction n with
  | zero => intro hn; simp [pow, one]
  | succ n ih =>
    intro hn
    simp only [pow, mul]
    rw [sumFinRat_congr (g := fun i : Fin (n + 2) =>
        if i = ⟨n, by omega⟩ then (g ⟨1, hm⟩) ^ (n + 1) else 0) (fun i => by
      by_cases hi : i = ⟨n, by omega⟩
      · subst hi
        have hsub : (⟨n + 1 - n, by omega⟩ : Fin m) = ⟨1, hm⟩ := Fin.ext (by simp)
        simp only [ite_true, hsub, ih (by omega), Rat.pow_succ]
      · simp only [hi, ite_false]
        by_cases hlt : i.val < n
        · rw [pow_vanish_below g (by omega) hg0 n ⟨i.val, by omega⟩ hlt]; grind
        · have hsub : n + 1 - i.val = 0 := by
            have : i.val ≠ n := fun hv => hi (Fin.ext hv)
            omega
          have hfin : (⟨n + 1 - i.val, by omega⟩ : Fin m) = ⟨0, by omega⟩ := Fin.ext hsub
          rw [hfin, hg0]; grind)]
    rw [sumFinRat_single]

end FPS

end FJ.Lattices.LongShadows
