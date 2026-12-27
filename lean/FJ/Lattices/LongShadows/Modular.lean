import FJ.Lattices.LongShadows.Algebra

/-!
# Sums of squares modulo an arbitrary positive integer

For the row-code extension we represent every unit modulo an odd integer by
two squares. We keep the first coordinate invertible, combining local choices
by the Chinese remainder theorem. At two we use an odd square root of `-7`
to obtain the three-square congruence for the quaternion graph.
-/

namespace FJ.Lattices.LongShadows

/-- Bézout coefficients for an integer invertible modulo `m`. -/
theorem exists_bezout_int {m : Nat} {a : Int} (h : Nat.Coprime m a.natAbs) :
    ∃ x y : Int, a * x + (m : Int) * y = 1 := by
  have aux : ∀ m n : Nat, Nat.Coprime m n → ∃ x y : Int, (m : Int) * x + n * y = 1 := by
    intro m n
    induction m, n using Nat.gcd.induction with
    | H0 n =>
      intro hn
      have hn' := (Nat.coprime_zero_left n).mp hn
      exact ⟨0, 1, by simp [hn']⟩
    | H1 m n _ ih =>
      intro hmn
      rw [Nat.Coprime, Nat.gcd_rec] at hmn
      obtain ⟨x, y, hxy⟩ := ih hmn
      refine ⟨y - (n / m : Nat) * x, x, ?_⟩
      have he := congrArg (fun z : Nat => (z : Int)) (Nat.mod_add_div n m)
      simp only [Int.natCast_add, Int.natCast_mul] at he
      grind
  obtain ⟨x, y, hxy⟩ := aux m a.natAbs h
  obtain ⟨z, hz⟩ := Int.dvd_natAbs_self (a := a)
  exact ⟨z * y, x, by rw [hz] at hxy; grind⟩

/-- Two congruences with coprime moduli have a simultaneous integral lift. -/
theorem exists_crt_int {m n : Nat} (h : Nat.Coprime m n) (a b : Int) :
    ∃ c : Int, (m : Int) ∣ c - a ∧ (n : Int) ∣ c - b := by
  obtain ⟨u, v, huv⟩ := exists_bezout_int (m := m) (a := n) h
  exact ⟨a + m * (v * (b - a)), ⟨v * (b - a), by omega⟩, ⟨u * (a - b), by grind⟩⟩

/-- A natural prime, characterized by its positive divisors. -/
def Prime (p : Nat) : Prop := 1 < p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- The least divisor above one is prime. -/
theorem exists_prime_factor {m : Nat} (hm : 1 < m) : ∃ p : Nat, Prime p ∧ p ∣ m := by
  obtain ⟨p, ⟨hp, hpm⟩, hmin⟩ := exists_min_nat (fun d => 1 < d ∧ d ∣ m)
    ⟨m, hm, Nat.dvd_refl m⟩
  refine ⟨p, ⟨hp, ?_⟩, hpm⟩
  intro d hd
  have hlo : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
  have hhi := Nat.le_of_dvd (by omega : 0 < p) hd
  have hsmall : d < p → ¬ 1 < d := fun h h' => hmin d h ⟨h', Nat.dvd_trans hd hpm⟩
  omega

theorem Prime.coprime_of_not_dvd {p : Nat} (hp : Prime p) {k : Nat}
    (h : ¬ p ∣ k) : Nat.Coprime p k := by
  rcases hp.2 _ (Nat.gcd_dvd_left p k) with hc | he
  · exact hc
  · exact False.elim (h (Nat.gcd_eq_left_iff_dvd.mp he))

namespace Modular

private theorem odd_coprime_two {m : Nat} (hm : m % 2 = 1) : Nat.Coprime m 2 := by
  apply Nat.Coprime.symm
  rw [Nat.Coprime, Nat.gcd_rec, hm, Nat.gcd_one_left]

private theorem coprime_congr {m : Nat} {a b : Int}
    (ha : Nat.Coprime m a.natAbs) (hd : (m : Int) ∣ b - a) :
    Nat.Coprime m b.natAbs := by
  change Int.gcd m b = 1
  have e := Int.gcd_add_right_right_of_dvd a hd
  rw [show a + (b - a) = b by omega] at e
  exact e.trans ha

private theorem dvd_sq_sub_sq {m a b : Int} (hd : m ∣ a - b) :
    m ∣ a * a - b * b := by
  rw [show a * a - b * b = (a - b) * (a + b) by grind]
  exact Int.dvd_mul_of_dvd_left hd

/-- The extra coprimality condition lets us always lift the first square. -/
private def Represents (m : Nat) (r : Int) : Prop :=
  ∃ a b : Int, (m : Int) ∣ a * a + b * b - r ∧ Nat.Coprime m a.natAbs

private theorem Represents.congr {m : Nat} {r s : Int} (h : Represents m r)
    (hd : (m : Int) ∣ s - r) : Represents m s := by
  obtain ⟨a, b, hab, ha⟩ := h
  refine ⟨a, b, ?_, ha⟩
  have he := Int.dvd_sub hab hd
  rwa [show a * a + b * b - r - (s - r) = a * a + b * b - s by omega] at he

private theorem Represents.crt {m n : Nat} {r : Int} (hm : Represents m r)
    (hn : Represents n r) (h : Nat.Coprime m n) : Represents (m * n) r := by
  obtain ⟨a, b, hab, ha⟩ := hm
  obtain ⟨c, d, hcd, hc⟩ := hn
  obtain ⟨x, hxa, hxc⟩ := exists_crt_int h a c
  obtain ⟨y, hyb, hyd⟩ := exists_crt_int h b d
  refine ⟨x, y, ?_, (coprime_congr ha hxa).mul_left (coprime_congr hc hxc)⟩
  have lift {k u v : Int} (hu : k ∣ x - u) (hv : k ∣ y - v)
      (huv : k ∣ u * u + v * v - r) : k ∣ x * x + y * y - r := by
    have e := Int.dvd_add (Int.dvd_add (dvd_sq_sub_sq hu) (dvd_sq_sub_sq hv)) huv
    rwa [show x * x - u * u + (y * y - v * v) + (u * u + v * v - r) =
      x * x + y * y - r by omega] at e
  exact Int.ofNat_dvd_left.mpr (h.mul_dvd_of_dvd_of_dvd
    (Int.ofNat_dvd_left.mp (lift hxa hyb hab)) (Int.ofNat_dvd_left.mp (lift hxc hyd hcd)))

/-! ### The prime step -/

/-- Two lists of residues, each with more than half the residues and no
repetitions, have a common value. -/
private theorem residues_meet {p : Nat} (hp : 0 < p) (f g : Nat → Int)
    (hf : ∀ i j : Nat, i < j → j ≤ p / 2 → ¬ (p : Int) ∣ f i - f j)
    (hg : ∀ i j : Nat, i < j → j ≤ p / 2 → ¬ (p : Int) ∣ g i - g j) :
    ∃ i j : Nat, (p : Int) ∣ f i - g j := by
  let values (u : Nat → Int) := (List.range (p / 2 + 1)).map fun i => u i % (p : Int)
  let allValues := (List.range p).map fun i : Nat => (i : Int)
  have sub (u : Nat → Int) : values u ⊆ allValues := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    have hlo := Int.emod_nonneg (u i) (by omega : (p : Int) ≠ 0)
    have hhi := Int.emod_lt_of_pos (u i) (by omega : 0 < (p : Int))
    exact List.mem_map.mpr ⟨(u i % (p : Int)).toNat, List.mem_range.mpr (by omega),
      Int.toNat_of_nonneg hlo⟩
  have nd (u : Nat → Int)
      (hu : ∀ i j : Nat, i < j → j ≤ p / 2 → ¬ (p : Int) ∣ u i - u j) :
      (values u).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ List.pairwise_lt_range
    intro i j _ hj hij he
    exact hu i j hij (Nat.le_of_lt_succ (List.mem_range.mp hj))
      (Int.dvd_iff_emod_eq_zero.mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp he))
  apply Classical.byContradiction
  intro h
  have hall : (values f ++ values g).Nodup := by
    refine List.nodup_append.mpr ⟨nd f hf, nd g hg, ?_⟩
    intro x hx y hy he
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
    exact h ⟨i, j, Int.dvd_iff_emod_eq_zero.mpr
      (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp he)⟩
  have hlen := hall.length_le_of_subset (List.append_subset.mpr ⟨sub f, sub g⟩)
  simp only [values, allValues, List.length_append, List.length_map, List.length_range] at hlen
  omega

/-- On the lower half of the interval the squares are distinct modulo a prime. -/
private theorem square_injective {p : Nat} (hp : Prime p)
    (i j : Nat) (hij : i < j) (hj : j ≤ p / 2) :
    ¬ (p : Int) ∣ (i : Int) * i - (j : Int) * j := by
  intro hd
  rw [show (i : Int) * i - (j : Int) * j =
    ((i : Int) - j) * ((i : Int) + j) by grind] at hd
  have hmul := Int.ofNat_dvd_left.mp hd
  rw [Int.natAbs_mul] at hmul
  have hcop : Nat.Coprime p ((i : Int) - j).natAbs := by
    apply hp.coprime_of_not_dvd
    intro he
    have := Nat.eq_zero_of_dvd_of_lt he (by omega)
    omega
  have hsum := hcop.dvd_of_dvd_mul_left hmul
  have := Nat.eq_zero_of_dvd_of_lt hsum (by omega)
  omega

private theorem represents_prime {p : Nat} {r : Int} (hp : Prime p)
    (hr : Nat.Coprime p r.natAbs) : Represents p r := by
  have hp1 := hp.1
  obtain ⟨i, j, h⟩ := residues_meet (by omega : 0 < p)
    (fun i => (i : Int) * i) (fun j => r - (j : Int) * j) (square_injective hp)
    (by
      intro i j hij hj hd
      apply square_injective hp i j hij hj
      rw [show (i : Int) * i - (j : Int) * j =
        -(r - (i : Int) * i - (r - (j : Int) * j)) by omega]
      exact Int.dvd_neg.mpr hd)
  have e : (p : Int) ∣ (i : Int) * i + (j : Int) * j - r := by
    rw [show (i : Int) * i + (j : Int) * j - r =
      (i : Int) * i - (r - (j : Int) * j) by omega]
    exact h
  by_cases hi : p ∣ i
  · have hj : ¬ p ∣ j := by
      intro hj
      have hsum : (p : Int) ∣ (i : Int) * i + (j : Int) * j := Int.dvd_add
        (Int.dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hi))
        (Int.dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hj))
      have hd := (Int.dvd_iff_dvd_of_dvd_sub e).mp hsum
      have := hr.eq_one_of_dvd (Int.ofNat_dvd_left.mp hd)
      omega
    exact ⟨j, i, by rw [Int.add_comm]; exact e, hp.coprime_of_not_dvd hj⟩
  · exact ⟨i, j, e, hp.coprime_of_not_dvd hi⟩

/-! ### Odd moduli -/

/-- When `p` already divides `n`, the quadratic error after changing `a` by
`n * t` vanishes modulo `p * n`. The linear coefficient is invertible. -/
private theorem Represents.lift {p n : Nat} {r : Int} (h : Represents n r)
    (hp : Nat.Coprime p 2) (hd : p ∣ n) : Represents (p * n) r := by
  obtain ⟨a, b, ⟨z, hz⟩, ha⟩ := h
  have ha' := ha.coprime_dvd_left hd
  have hu : Nat.Coprime p (2 * a).natAbs := by
    rw [Int.natAbs_mul]
    exact hp.mul_right ha'
  obtain ⟨x, y, hxy⟩ := exists_bezout_int hu
  let t := -(x * z)
  have he : (p : Int) ∣ z + 2 * a * t := ⟨y * z, by dsimp [t]; grind⟩
  have hd' := Int.natCast_dvd_natCast.mpr hd
  have hc : (n : Int) ∣ a + n * t - a := ⟨t, by omega⟩
  refine ⟨a + n * t, b, ?_, (coprime_congr ha' (Int.dvd_trans hd' hc)).mul_left
    (coprime_congr ha hc)⟩
  rw [Int.natCast_mul, Int.mul_comm (p : Int),
    show (a + n * t) * (a + n * t) + b * b - r =
      (n : Int) * (z + 2 * a * t + n * (t * t)) by grind]
  exact Int.mul_dvd_mul_left _ (Int.dvd_add he (Int.dvd_mul_of_dvd_left hd'))

/-- Strip one prime at a time. A new prime uses CRT, a repeated prime
uses the linear lift, so no factorization data need be chosen beforehand. -/
private theorem represents_odd {m : Nat} {r : Int} (hm : Nat.Coprime m 2)
    (hr : Nat.Coprime m r.natAbs) : Represents m r := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases h : 1 < m
    · obtain ⟨p, hp, n, rfl⟩ := exists_prime_factor h
      have hn : 0 < n := Nat.pos_of_dvd_of_pos (Nat.dvd_mul_left n p) (by omega)
      have hlt : n < p * n := by simpa using Nat.mul_lt_mul_of_pos_right hp.1 hn
      have hrep := ih n hlt hm.coprime_mul_left hr.coprime_mul_left
      by_cases hd : p ∣ n
      · exact hrep.lift hm.coprime_mul_right hd
      · exact (represents_prime hp hr.coprime_mul_right).crt hrep (hp.coprime_of_not_dvd hd)
    · have hne : m ≠ 0 := by intro he; simp [he] at hm
      have h1 : m = 1 := by omega
      subst m
      exact ⟨0, 0, by simp, Nat.coprime_one_left _⟩

/-! ### The power of two -/

private theorem split_two_part {m : Nat} (hm : 0 < m) :
    ∃ n k : Nat, n % 2 = 1 ∧ m = n * 2 ^ k := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases Nat.mod_two_eq_zero_or_one m with he | ho
    · obtain ⟨n, k, hn, hnk⟩ := ih (m / 2) (by omega) (by omega)
      refine ⟨n, k + 1, hn, ?_⟩
      rw [Nat.pow_succ, ← Nat.mul_assoc, ← hnk]
      omega
    · exact ⟨m, 0, ho, by simp⟩

/-- Starting at modulus eight, if the error is `8 * n * z`, adjusting
the odd root by `4 * n * z` makes the error divisible by `16 * n`. -/
private theorem root_neg_seven (k : Nat) :
    ∃ a : Int, 2 ∣ a - 1 ∧ 8 * ((2 ^ k : Nat) : Int) ∣ a * a + 7 := by
  induction k with
  | zero => exact ⟨1, by decide, by decide⟩
  | succ k ih =>
    obtain ⟨a, ⟨x, hx⟩, ⟨z, hz⟩⟩ := ih
    let n : Int := ((2 ^ k : Nat) : Int)
    change a * a + 7 = 8 * n * z at hz
    refine ⟨a + 4 * n * z, ⟨x + 2 * n * z, by grind⟩, ⟨(x + 1) * z + n * z * z, ?_⟩⟩
    rw [Nat.pow_succ, Int.natCast_mul]
    change (a + 4 * n * z) * (a + 4 * n * z) + 7 = 8 * (n * 2) * _
    grind

private theorem represents_two_power (k : Nat) : Represents (2 ^ k) (-6) := by
  obtain ⟨a, ha, hd⟩ := root_neg_seven k
  have hc : Nat.Coprime 2 a.natAbs := coprime_congr (a := 1) (by simp) ha
  refine ⟨a, 1, ?_, hc.pow_left k⟩
  have he := Int.dvd_trans (Int.dvd_mul_left _ _) hd
  rwa [show a * a + 7 = a * a + 1 * 1 - (-6) by omega] at he

end Modular

/-- Every unit modulo an odd integer is a sum of two squares, with
the first coordinate itself a unit. -/
theorem exists_two_squares_of_coprime {m : Nat} {r : Int} (hm : m % 2 = 1)
    (hr : Nat.Coprime m r.natAbs) :
    ∃ u v : Int, (m : Int) ∣ u * u + v * v - r ∧ Nat.Coprime m u.natAbs :=
  Modular.represents_odd (Modular.odd_coprime_two hm) hr

/-- The two rows for the self-dual extension in Appendix A and Paper III §2. -/
theorem exists_two_squares_neg_one {m : Nat} (hm : m % 2 = 1) :
    ∃ u v : Int, (m : Int) ∣ u * u + v * v + 1 := by
  obtain ⟨u, v, h, _⟩ := exists_two_squares_of_coprime (r := -1) hm (by simp)
  exact ⟨u, v, by simpa [Int.sub_eq_add_neg] using h⟩

/-- Quaternion coefficients for §12. The first coordinate is a unit modulo
the full modulus, so it acts injectively on any group killed by `m`. -/
theorem exists_quaternion_coefficients {m : Nat} (hm : 0 < m) :
    ∃ a b c : Int, (m : Int) ∣ a * a + b * b + c * c + 2 ∧
      ∃ x y : Int, a * x + (m : Int) * y = 1 := by
  obtain ⟨n, k, hn, rfl⟩ := Modular.split_two_part hm
  have hn2 := Modular.odd_coprime_two hn
  have hcrt := hn2.pow_right k
  obtain ⟨c, hc0, hc2⟩ := exists_crt_int hcrt 0 2
  have ho : Modular.Represents n (-2) :=
    Modular.represents_odd hn2 (by simpa using hn2)
  have ho' : Modular.Represents n (-2 - c * c) := by
    apply ho.congr
    rw [show -2 - c * c - (-2) = -(c * c - 0 * 0) by omega]
    exact Int.dvd_neg.mpr (Modular.dvd_sq_sub_sq hc0)
  have ht : Modular.Represents (2 ^ k) (-2 - c * c) := by
    apply (Modular.represents_two_power k).congr
    rw [show -2 - c * c - (-6) = -(c * c - 2 * 2) by omega]
    exact Int.dvd_neg.mpr (Modular.dvd_sq_sub_sq hc2)
  obtain ⟨a, b, hd, ha⟩ := ho'.crt ht hcrt
  refine ⟨a, b, c, ?_, exists_bezout_int ha⟩
  rwa [show a * a + b * b + c * c + 2 = a * a + b * b - (-2 - c * c) by omega]

end FJ.Lattices.LongShadows
