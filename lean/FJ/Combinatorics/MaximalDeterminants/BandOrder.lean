import FJ.Combinatorics.MaximalDeterminants.BandConverse

/-! Strict ordering of the five values by a finite binomial estimate. -/

namespace FJ.MaxDet

variable {x n : Rat} {m : Nat}

theorem binomial_bounds (p : 0 ≤ x) (q : x ≤ 1) (m : Nat) :
    1-m*x ≤ (1-x)^m ∧ (1-x)^m ≤ 1-m*x + (m : Rat)*(m-1)*x*x/2 := by
  induction m with
  | zero => simp; grind
  | succ m ih =>
    have a := Rat.mul_le_mul_of_nonneg_right ih.1 (show 0 ≤ 1-x by grind)
    have b := Rat.mul_le_mul_of_nonneg_right ih.1 p
    have c := Rat.mul_nonneg (show 0 ≤ (m : Rat) from Rat.natCast_nonneg) (sq_nonneg x)
    rw [Rat.pow_succ,Rat.natCast_add,Rat.natCast_ofNat]
    obtain ⟨_,u⟩ := ih
    grind

theorem binomial_strict (p : 0 < x) (q : x ≤ 1) (v : 1 < m) :
    1-m*x < (1-x)^m ∧ (1-x)^m < 1-m*x + (m*x)*(m*x)/2 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  have f := (binomial_bounds (Rat.le_of_lt p) q (k+1)).2
  have a := Rat.mul_le_mul_of_nonneg_right (binomial_bounds (Rat.le_of_lt p) q k).1
    (show 0 ≤ 1-x by grind)
  have b := Rat.mul_pos (Rat.natCast_pos.mpr (show 0 < k by omega)) (Rat.mul_pos p p)
  have c := Rat.mul_pos p p
  rw [Nat.succ_eq_add_one]
  rw [Rat.pow_succ,Rat.natCast_add,Rat.natCast_ofNat] at f ⊢
  grind

namespace Band

def lone (n : Rat) := 1-2/n
def minorPair (n : Rat) := 1-4/n+8/n^2
def matchingValue (n : Rat) (m : Nat) := (1-16/n^2)^m
def endpoint (n : Rat) := 1-4/n

theorem band_order (p : 1024 ≤ n) (t : 4*(m : Rat) = n) :
    0 < endpoint n ∧ endpoint n < matchingValue n m ∧
    matchingValue n m < minorPair n ∧ minorPair n < lone n ∧ lone n < 1 := by
  have v : 1 < m := Rat.natCast_lt_natCast.mp (by rw [Rat.natCast_ofNat]; grind)
  obtain ⟨a,b⟩ := inverse_small p
  have c := Rat.mul_le_mul_of_nonneg_right b (Rat.le_of_lt a)
  have f := Rat.mul_pos a a
  have z : 0 < n := by grind
  have u : 16/n^2 = 16*n⁻¹*n⁻¹ := by
    simp only [Rat.div_def,Rat.pow_succ,Rat.pow_zero,Rat.one_mul,Rat.inv_mul_rev]; grind
  have h := binomial_strict (x := 16/n^2) (by rw [u]; grind) (by rw [u]; grind) v
  have y : (m : Rat)*(16/n^2) = 4*n⁻¹ := by
    rw [u,show (m : Rat)*(16*n⁻¹*n⁻¹) = 4*(4*(m : Rat))*n⁻¹*n⁻¹ by grind,t]
    grind
  rw [y] at h
  unfold endpoint matchingValue minorPair lone
  rw [show 8/n^2 = 8*n⁻¹*n⁻¹ by
    simp only [Rat.div_def,Rat.pow_succ,Rat.pow_zero,Rat.one_mul,Rat.inv_mul_rev]; grind,
    Rat.div_def 4 n,Rat.div_def 2 n]
  grind

end Band
end FJ.MaxDet
