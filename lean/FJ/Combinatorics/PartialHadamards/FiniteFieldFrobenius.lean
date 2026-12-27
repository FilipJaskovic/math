import FJ.Combinatorics.PartialHadamards.FiniteFieldBasic
import FJ.Lattices.LongShadows.Poly

/-!
# Prime fields and the Frobenius identity

The middle binomial coefficients vanish in every field in which the sum
of `p` copies of one is zero. We use this first for `p` and then iterate.
-/
namespace FJ.Combinatorics.PartialHadamards.FieldOps

open FJ.Lattices.LongShadows

variable {α β : Type} {p q : Nat} (F : FieldOps α)

def nat : Nat → α
  | 0 => F.zero
  | n+1 => F.add (nat n) F.one

def pow (a : α) : Nat → α
  | 0 => F.one
  | n+1 => F.mul a (pow a n)

theorem nat_zero : F.nat 0 = F.zero := rfl

theorem nat_one : F.nat 1 = F.one := F.zero_add _

theorem nat_add (m n : Nat) : F.nat (m+n) = F.add (F.nat m) (F.nat n) := by
  induction n with
  | zero => exact (F.add_zero _).symm
  | succ n ih => rw [Nat.add_succ, nat, ih, F.add_assoc]; rfl

theorem nat_mul (m n : Nat) : F.nat (m*n) = F.mul (F.nat m) (F.nat n) := by
  induction n with
  | zero => exact (F.mul_zero _).symm
  | succ n ih =>
    rw [Nat.mul_succ, F.nat_add, ih, nat, F.mul_add, F.mul_one]

theorem nat_of_dvd (h : F.nat p = F.zero) (hd : p ∣ q) : F.nat q = F.zero := by
  obtain ⟨k, rfl⟩ := hd
  rw [F.nat_mul, h, F.zero_mul]

theorem pow_zero (a : α) : F.pow a 0 = F.one := rfl

theorem pow_one (a : α) : F.pow a 1 = a := F.mul_one _

theorem pow_succ (a : α) (n : Nat) : F.pow a (n+1) = F.mul a (F.pow a n) := rfl

theorem zero_pow (h : 0 < q) : F.pow F.zero q = F.zero := by
  cases q with
  | zero => omega
  | succ n => exact F.zero_mul _

theorem one_pow (q : Nat) : F.pow F.one q = F.one := by
  induction q with
  | zero => rfl
  | succ n ih => rw [F.pow_succ, F.one_mul, ih]

theorem mul_pow (a b : α) (n : Nat) :
    F.pow (F.mul a b) n = F.mul (F.pow a n) (F.pow b n) := by
  induction n with
  | zero => exact (F.mul_one _).symm
  | succ n ih =>
    rw [F.pow_succ, F.pow_succ, F.pow_succ, ih]
    ac_rfl

theorem pow_add (a : α) (m n : Nat) :
    F.pow a (m + n) = F.mul (F.pow a m) (F.pow a n) := by
  induction n with
  | zero => exact (F.mul_one _).symm
  | succ n ih =>
    rw [Nat.add_succ, F.pow_succ, F.pow_succ, ih]
    ac_rfl

theorem pow_mul (a : α) (m n : Nat) : F.pow a (m * n) = F.pow (F.pow a m) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ, F.pow_add, ih, F.pow_succ, F.mul_comm]

theorem Hom.nat {F : FieldOps α} {G : FieldOps β} (f : F.Hom G) (n : Nat) :
    f.map (F.nat n) = G.nat n := by
  induction n with
  | zero => exact f.zero
  | succ n ih => rw [FieldOps.nat, f.add, f.one, ih]; rfl

theorem Hom.pow {F : FieldOps α} {G : FieldOps β} (f : F.Hom G) (a : α) (n : Nat) :
    f.map (F.pow a n) = G.pow (f.map a) n := by
  induction n with
  | zero => exact f.one
  | succ n ih => rw [F.pow_succ, f.mul, ih]; rfl

private theorem inv_mod_prime (hp : Prime p) [NeZero p] (a : Fin p) (ha : a ≠ 0) :
    ∃ b : Fin p, a * b = 1 := by
  have hp1 := hp.1
  have hpos : 0 < a.val := Nat.pos_of_ne_zero (fun he => ha (Fin.ext he))
  have hc : Nat.Coprime p a.val := hp.coprime_of_not_dvd fun h =>
    Nat.not_le_of_lt a.isLt (Nat.le_of_dvd hpos h)
  obtain ⟨x, y, he⟩ := exists_bezout_int (m := p) (a := a.val) hc
  have hlo := Int.emod_nonneg x (by omega : (p : Int) ≠ 0)
  have hhi := Int.emod_lt_of_pos x (by omega : (0 : Int) < p)
  refine ⟨⟨(x % p).toNat, by omega⟩, Fin.ext ?_⟩
  have h1 : (1 : Fin p).val = 1 := Nat.mod_eq_of_lt hp1
  have hmod := congrArg (fun z : Int => z % p) he
  rw [Int.add_mul_emod_self_left, Int.mul_emod,
    Int.emod_eq_of_lt (by omega : (0 : Int) ≤ a.val) (by omega : (a.val : Int) < p),
    Int.emod_eq_of_lt (by decide : (0 : Int) ≤ 1) (by omega : (1 : Int) < p)] at hmod
  rw [Fin.val_mul, h1, ← Int.natCast_inj, Int.natCast_emod, Int.natCast_mul]
  simp only [Int.toNat_of_nonneg hlo]
  exact hmod

/-- Arithmetic modulo a prime. -/
def primeField (hp : Prime p) : FieldOps (Fin p) :=
  letI : NeZero p := ⟨Nat.ne_of_gt (Nat.lt_trans (by decide) hp.1)⟩
  { zero := 0
    one := 1
    add := (· + ·)
    neg := (- ·)
    mul := (· * ·)
    add_zero := Fin.add_zero
    add_comm := Lean.Grind.Semiring.add_comm
    add_assoc := Lean.Grind.Semiring.add_assoc
    add_neg_cancel := fun a => by
      rw [Lean.Grind.Semiring.add_comm, Lean.Grind.Ring.neg_add_cancel]
    mul_one := Fin.mul_one
    mul_comm := Fin.mul_comm
    mul_assoc := Fin.mul_assoc
    mul_add := Lean.Grind.Semiring.left_distrib
    zero_ne_one := by
      have h1 : (1 : Fin p).val = 1 := Nat.mod_eq_of_lt hp.1
      exact Fin.ne_of_val_ne (by rw [h1, Fin.val_zero]; decide)
    exists_inv := inv_mod_prime hp }

theorem primeField_nat (hp : Prime p) : (primeField hp).nat p = (primeField hp).zero := by
  letI : NeZero p := ⟨Nat.ne_of_gt (Nat.lt_trans (by decide) hp.1)⟩
  have he : ∀ n : Nat, (primeField hp).nat n = Fin.ofNat p n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [nat, ih]
      change Fin.ofNat p n + (1 : Fin p) = Fin.ofNat p (n+1)
      rw [Fin.ofNat_add, show (1 : Fin p).val = 1 from Nat.mod_eq_of_lt hp.1]
  rw [he]
  exact Fin.ext (Nat.mod_self _)

/-! ### The binomial sum -/

private def sum (f : Nat → α) : Nat → α
  | 0 => F.zero
  | n+1 => F.add (sum f n) (f n)

private theorem sum_head (f : Nat → α) (n : Nat) :
    sum F f (n+1) = F.add (f 0) (sum F (fun i => f (i+1)) n) := by
  induction n with
  | zero => exact (F.zero_add _).trans (F.add_zero _).symm
  | succ n ih =>
    rw [sum, ih, F.add_assoc]
    rfl

private theorem sum_add (f g : Nat → α) (n : Nat) :
    sum F (fun i => F.add (f i) (g i)) n = F.add (sum F f n) (sum F g n) := by
  induction n with
  | zero => exact (F.zero_add _).symm
  | succ n ih =>
    simp only [sum, ih]
    ac_rfl

private theorem sum_mul (a : α) (f : Nat → α) (n : Nat) :
    sum F (fun i => F.mul a (f i)) n = F.mul a (sum F f n) := by
  induction n with
  | zero => exact (F.mul_zero _).symm
  | succ n ih => simp only [sum, ih, F.mul_add]

private theorem sum_zero (f : Nat → α) (n : Nat) (h : ∀ i < n, f i = F.zero) :
    sum F f n = F.zero := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum, h _ (by omega), F.add_zero, ih (fun i hi => h i (by omega))]

private def term (a b : α) (n i : Nat) : α :=
  F.mul (F.nat (binomNat n i)) (F.mul (F.pow a i) (F.pow b (n-i)))

private theorem term_first (a b : α) (n : Nat) : term F a b n 0 = F.pow b n := by
  rw [term, binomNat_zero_right, F.nat_one, F.one_mul, F.pow_zero, F.one_mul, Nat.sub_zero]

private theorem term_last (a b : α) (n : Nat) : term F a b n n = F.pow a n := by
  rw [term, binomNat_self, F.nat_one, F.one_mul, Nat.sub_self, F.pow_zero, F.mul_one]

private theorem term_out (a b : α) (n : Nat) : term F a b n (n+1) = F.zero := by
  rw [term, binomNat_gt (by omega), F.nat_zero, F.zero_mul]

private theorem term_succ (a b : α) (n i : Nat) :
    term F a b (n+1) (i+1) = F.add (F.mul a (term F a b n i))
      (F.mul b (term F a b n (i+1))) := by
  simp only [term, binomNat, F.nat_add, Nat.add_sub_add_right, F.add_mul, F.pow_succ]
  congr 1
  · ac_rfl
  · by_cases hi : i < n
    · rw [show n-i = n-(i+1)+1 by omega, F.pow_succ]
      ac_rfl
    · rw [binomNat_gt (by omega : n < i + 1), F.nat_zero, F.zero_mul, F.zero_mul, F.mul_zero]

private theorem binomial (a b : α) (n : Nat) :
    F.pow (F.add a b) n = sum F (term F a b n) (n+1) := by
  induction n with
  | zero => rw [sum, sum, F.zero_add, term_first, F.pow_zero, F.pow_zero]
  | succ n ih =>
    rw [F.pow_succ, ih, F.add_mul, sum_head F (term F a b (n+1)), term_first, F.pow_succ]
    simp only [term_succ]
    rw [sum_add, sum_mul, sum_mul]
    have he : F.add (F.pow b n) (sum F (fun i => term F a b n (i+1)) (n+1)) =
        sum F (term F a b n) (n+1) := by
      rw [← term_first F a b n, ← sum_head, sum, term_out, F.add_zero]
    rw [F.add_left_comm (F.mul b (F.pow b n)), ← F.mul_add, he]

private theorem coprime_fact (hp : Prime p) (n : Nat) (hn : n < p) :
    Nat.Coprime p (factNat n) := by
  induction n with
  | zero => exact Nat.coprime_one_right _
  | succ n ih =>
    rw [factNat]
    exact (hp.coprime_of_not_dvd (fun hd =>
      Nat.not_le_of_lt hn (Nat.le_of_dvd (Nat.succ_pos _) hd))).mul_right (ih (by omega))

private theorem dvd_binom (hp : Prime p) {i : Nat} (hi : 0 < i) (hlt : i < p) :
    p ∣ binomNat p i := by
  apply ((coprime_fact hp _ hlt).mul_right
    (coprime_fact hp (p-i) (by omega))).dvd_of_dvd_mul_right
  rw [binomNat_fact _ _ (by omega)]
  cases p with
  | zero => omega
  | succ p => exact Nat.dvd_mul_right _ _

theorem frobenius_prime (hp : Prime p) (hchar : F.nat p = F.zero) (a b : α) :
    F.pow (F.add a b) p = F.add (F.pow a p) (F.pow b p) := by
  rw [binomial, sum, term_last, F.add_comm]
  cases p with
  | zero => exact False.elim (Nat.not_lt_zero _ hp.1)
  | succ p =>
    rw [sum_head, term_first]
    have he : sum F (fun i => term F a b (p+1) (i+1)) p = F.zero := by
      apply sum_zero
      intro i hi
      rw [term, F.nat_of_dvd hchar (dvd_binom hp (by omega) (by omega)), F.zero_mul]
    rw [he, F.add_zero]

theorem frobenius (hp : Prime p) (hchar : F.nat p = F.zero) (a b : α) (n : Nat) :
    F.pow (F.add a b) (p^n) = F.add (F.pow a (p^n)) (F.pow b (p^n)) := by
  induction n with
  | zero => simp [F.pow_one]
  | succ n ih =>
    rw [Nat.pow_succ, F.pow_mul, F.pow_mul, F.pow_mul, ih, F.frobenius_prime hp hchar]

end FJ.Combinatorics.PartialHadamards.FieldOps
