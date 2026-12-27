import FJ.Lattices.LongShadows.Lattice

/-!
# Taylor moments of a Laurent polynomial on pairs

The exponents in the ungrouped sum may be negative. Once all coefficients outside
`[0,d]` vanish, testing the coefficients against any function on the integers gives
the same answer as testing the original pair sum. This allows the binomial moments
at both signs to be computed before grouping the pairs.
-/

namespace FJ.Lattices.LongShadows.PairLaurent

def parity (j : Int) : Rat := if j % 2 = 0 then 1 else -1

theorem parity_nat (j : Nat) : parity j = (-1 : Rat) ^ j := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [Rat.pow_succ, ← ih]
    unfold parity
    split <;> split <;> first | omega | grind

theorem parity_sub (j k : Nat) :
    parity ((j : Int) - k) = (-1 : Rat) ^ j * (-1 : Rat) ^ k := by
  rw [← parity_nat, ← parity_nat]
  unfold parity
  split <;> split <;> split <;> first | omega | grind

variable {α : Type _} (xs : List α) (δ : α → α → Int) (c : α → α → Rat)

/-- Coefficient at the integer exponent `j`, allowing negative exponents. -/
def coeff (j : Int) : Rat :=
  sumListRat (xs.map fun x =>
    sumListRat (xs.map fun y => if j = δ x y then c x y else 0))

/-- The linear functional obtained by testing each pair's exponent against `f`. -/
def moment (f : Int → Rat) : Rat :=
  sumListRat (xs.map fun x =>
    sumListRat (xs.map fun y => c x y * f (δ x y)))

private theorem collect {B : Nat}
    (hB : ∀ x ∈ xs, ∀ y ∈ xs, -(B : Int) ≤ δ x y ∧ δ x y ≤ B)
    (f : Int → Rat) :
    sumListRat ((intRangeSym B).map fun j => coeff xs δ c j * f j) = moment xs δ c f := by
  unfold coeff moment
  simp only [← sumListRat_map_mul_right]
  rw [sumListRat_map_swap]
  apply sumListRat_map_congr
  intro x hx
  rw [sumListRat_map_swap]
  apply sumListRat_map_congr
  intro y hy
  have h := hB x hx y hy
  have hmem : δ x y ∈ intRangeSym B := mem_intRangeSym h.1 h.2
  rw [sumListRat_map_congr _ (g := fun j => if j = δ x y then c x y * f j else 0)
    (fun j _ => by by_cases hj : j = δ x y <;> simp [hj])]
  rw [sumListRat_map_single _ (intRangeSym_nodup B) (δ x y) (fun j => c x y * f j),
      if_pos hmem]

private theorem restrict_interval {B d : Nat} (hd : d ≤ B) (a : Int → Rat)
    (hz : ∀ j, j < 0 ∨ (d : Int) < j → a j = 0) :
    sumListRat ((intRangeSym B).map a) = sumFinRat (fun i : Fin (d + 1) => a i.val) := by
  let I := List.finRange (d + 1)
  have he : ∀ j : Int, a j = sumListRat (I.map fun i => if j = i.val then a j else 0) := by
    intro j
    by_cases hj : j < 0 ∨ (d : Int) < j
    · rw [hz j hj]
      exact (sumListRat_map_zero _ _ (by intro i _; simp)).symm
    let i₀ : Fin (d + 1) := ⟨j.toNat, by omega⟩
    have hi₀ : (i₀.val : Int) = j := by simp only [i₀]; omega
    rw [sumListRat_map_congr _ (g := fun i => if i = i₀ then a j else 0) (by
      intro i _
      have hiff : j = (i.val : Int) ↔ i = i₀ := by rw [← hi₀, Fin.ext_iff]; omega
      simp only [hiff])]
    exact (sumFinRat_single i₀ (fun _ => a j)).symm
  rw [sumListRat_map_congr _ (fun j _ => he j), sumListRat_map_swap]
  apply sumListRat_map_congr
  intro i _
  have hi : (i.val : Int) ∈ intRangeSym B := mem_intRangeSym (by omega) (by omega)
  rw [sumListRat_map_single _ (intRangeSym_nodup B) i.val a, if_pos hi]

/-- Group first, then discard the coefficients proved to vanish outside the interval. -/
theorem moment_eq {B d : Nat} (hd : d ≤ B)
    (hB : ∀ x ∈ xs, ∀ y ∈ xs, -(B : Int) ≤ δ x y ∧ δ x y ≤ B)
    (hz : ∀ j, j < 0 ∨ (d : Int) < j → coeff xs δ c j = 0)
    (f : Int → Rat) :
    moment xs δ c f =
    sumFinRat (fun i : Fin (d + 1) => coeff xs δ c i.val * f i.val) := by
  rw [← collect xs δ c hB]
  apply restrict_interval hd
  intro j hj
  rw [hz j hj, Rat.zero_mul]

/-- Swapping the variables incorporates the sign in the Taylor coefficients at `-1`. -/
theorem moment_parity
    (hs : ∀ x ∈ xs, ∀ y ∈ xs, δ x y = δ y x)
    (hp : ∀ x ∈ xs, ∀ y ∈ xs, c x y * parity (δ x y) = c y x)
    (f : Int → Rat) :
    moment xs δ c (fun j => parity j * f j) = moment xs δ c f := by
  unfold moment
  conv => rhs; rw [sumListRat_map_swap]
  apply sumListRat_map_congr
  intro x hx
  apply sumListRat_map_congr
  intro y hy
  rw [← Rat.mul_assoc, hp x hx y hy, hs x hx y hy]

/-- A nonzero constant coefficient and the two Taylor vanishings force `2t ≤ d`. -/
theorem order_bound {B d t : Nat} (hd : d ≤ B)
    (hB : ∀ x ∈ xs, ∀ y ∈ xs, -(B : Int) ≤ δ x y ∧ δ x y ≤ B)
    (hz : ∀ j, j < 0 ∨ (d : Int) < j → coeff xs δ c j = 0)
    (h0 : coeff xs δ c 0 ≠ 0)
    (hs : ∀ x ∈ xs, ∀ y ∈ xs, δ x y = δ y x)
    (hp : ∀ x ∈ xs, ∀ y ∈ xs, c x y * parity (δ x y) = c y x)
    (hm : ∀ k < t, moment xs δ c (fun j => binomRat (j : Rat) k) = 0) :
    2 * t ≤ d := by
  let a := fun k : Nat => coeff xs δ c k
  have ha : ∀ k, d + 1 ≤ k → a k = 0 := fun k hk => hz k (.inr (by omega))
  let p := RatPoly.ofBound a (d + 1) ha
  have hp0 : p ≠ 0 := by
    intro he
    apply h0
    change p.coeff 0 = 0
    rw [he, RatPoly.zero_coeff]
  have hlen : p.len ≤ d + 1 := RatPoly.ofBound_len_le _ _ _
  have hpos : RatPoly.polyDvd ((RatPoly.X - 1) ^ t) p := by
    apply RatPoly.dvd_X_sub_one_pow_of_binom_zero p hlen
    intro k hk
    have h := hm k hk
    rw [moment_eq xs δ c hd hB hz] at h
    simp only [Rat.intCast_natCast, binomRat_nat] at h
    exact h
  have hneg : RatPoly.polyDvd ((RatPoly.X + 1) ^ t) p := by
    apply RatPoly.dvd_X_add_one_pow_of_binom_zero p hlen
    intro k hk
    have h := (moment_parity xs δ c hs hp (fun j => binomRat (j : Rat) k)).trans (hm k hk)
    rw [moment_eq xs δ c hd hB hz] at h
    simp only [parity_nat, Rat.intCast_natCast, binomRat_nat, ← Rat.mul_assoc] at h
    exact h
  have hdeg := RatPoly.ord_one_add_ord_neg_one_le_deg hp0 hpos hneg
  unfold RatPoly.deg at hdeg
  omega

end FJ.Lattices.LongShadows.PairLaurent
