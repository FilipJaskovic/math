import FJ.Combinatorics.PartialHadamards.SignsBasic

/-!
# Congruences in the lifted code

Divisibility and parity are proved on integer vectors throughout. The even
part of the lift gives the identity `L(E) = ℤ·1 + 2D(E)`, which yields both
integrality of the scaled pairing and the characteristic congruence.
-/

namespace FJ.Combinatorics.PartialHadamards

open FJ.Lattices.LongShadows

variable {m n : Nat} {E : ModCode m n} {x y : IntVec n}

theorem sum_mod_two {x y : IntVec n} (h : ∀ i, x i % 2 = y i % 2) :
    sumFinInt x % 2 = sumFinInt y % 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumFinInt_succ, sumFinInt_succ y]
    rw [Int.add_emod, Int.add_emod (y 0), h 0, ih (fun i => h i.succ)]

theorem dotI_self_mod_two (x : IntVec n) : dotI x x % 2 = sumFinInt x % 2 := by
  apply sum_mod_two
  intro i
  rw [Int.mul_emod]
  rcases show x i % 2 = 0 ∨ x i % 2 = 1 by omega with h | h <;> rw [h] <;> decide

theorem IsSign.dot_mod_two (hx : IsSign x) (y : IntVec n) :
    dotI x y % 2 = sumFinInt y % 2 := by
  apply sum_mod_two
  intro i
  rcases hx i with he | he <;> rw [he] <;> omega

theorem IsSign.constParity (hx : IsSign x) : ConstParity x := by
  intro i j
  have := hx i
  have := hx j
  omega

theorem ConstParity.dot_mod_two (hx : ConstParity x) (y : IntVec n) (i : Fin n) :
    dotI x y % 2 = (x i * sumFinInt y) % 2 := by
  rw [← sumFinInt_mul_left]
  apply sum_mod_two
  intro j
  rw [Int.mul_emod, Int.mul_emod (x i), hx j i]

theorem odd_mul_mod_two {a : Int} (ha : a % 2 = 1) (b : Int) :
    (a*b) % 2 = b % 2 := by
  rw [Int.mul_emod, ha, Int.one_mul, Int.emod_emod]

namespace ModCode

theorem IsCode.sum_dvd (hE : E.IsCode) (hx : x ∈ E) : (m : Int) ∣ sumFinInt x := by
  rw [← dotI_ones_left]
  exact hE.orth hE.ones_mem hx

theorem IsCode.mu_add (hE : E.IsCode) (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2 = 1) :
    E.mu + 2*m*E.d = m*m := by
  obtain ⟨⟨x, hx, hnorm⟩, hmin⟩ := E.mu_spec hn hm hodd
  obtain ⟨y, hy, hy'⟩ := E.oddNorm_square hn hm hodd
  have hle : E.mu ≤ m*m := Int.ofNat_le.mp (by rw [← hy']; exact hmin y hy)
  have hdiv : m ∣ E.mu := Int.natCast_dvd_natCast.mp (hnorm ▸ hE.orth hx.1 hx.1)
  have heven : 2 ∣ m*m - E.mu := by
    have h := dotI_self_mod_two x
    rw [hnorm, hx.2] at h
    have hsq : m*m % 2 = 1 := by rw [Nat.mul_mod, hodd]
    omega
  have hcop : Nat.Coprime 2 m := by rw [Nat.Coprime, Nat.gcd_rec, hodd, Nat.gcd_one_left]
  have hd := hcop.mul_dvd_of_dvd_of_dvd heven (Nat.dvd_sub (Nat.dvd_mul_right m m) hdiv)
  rw [d, Nat.mul_div_cancel' hd]
  omega

theorem cancel_two (E : ModCode m n) (hodd : m%2 = 1) (hx : smulInt 2 x ∈ E) : x ∈ E := by
  let k := (m : Int) / 2
  have h : (m : Int) = 2*k + 1 := by unfold k; omega
  have hz := E.sub_mem (E.multiple_mem x) (E.smul_mem k hx)
  rwa [show subInt (smulInt (m : Int) x) (smulInt k (smulInt 2 x)) = x by
    funext j; simp only [subInt, smulInt]; rw [h]; grind] at hz

theorem L_subgroup (E : ModCode m n) : IsIntSubgroup E.L where
  zero_mem := ⟨E.zero_mem, by rw [sumFinInt_zero (zeroInt n) (fun _ => rfl)]; exact Int.dvd_zero _, fun _ _ => rfl⟩
  add_mem := by
    intro x y hx hy
    refine ⟨E.add_mem hx.1 hy.1, ?_, ?_⟩
    · unfold addInt
      rw [sumFinInt_add]
      exact Int.dvd_add hx.2.1 hy.2.1
    · intro i j
      unfold addInt
      rw [Int.add_emod, Int.add_emod (x j), hx.2.2 i j, hy.2.2 i j]
  neg_mem := by
    intro x hx
    refine ⟨E.neg_mem hx.1, ?_, ?_⟩
    · unfold negInt
      rw [sumFinInt_neg, Int.dvd_neg]
      exact hx.2.1
    · intro i j
      have := hx.2.2 i j
      unfold negInt
      omega

theorem K_subgroup (E : ModCode m n) : IsIntSubgroup E.K where
  zero_mem := ⟨E.zero_mem, sumFinInt_zero _ (fun _ => rfl), fun _ _ => rfl⟩
  add_mem := by
    intro x y hx hy
    refine ⟨E.add_mem hx.1 hy.1, ?_, ?_⟩
    · unfold addInt
      rw [sumFinInt_add, hx.2.1, hy.2.1]; rfl
    · intro i j
      unfold addInt
      rw [Int.add_emod, Int.add_emod (x j), hx.2.2 i j, hy.2.2 i j]
  neg_mem := by
    intro x hx
    refine ⟨E.neg_mem hx.1, ?_, ?_⟩
    · unfold negInt
      rw [sumFinInt_neg, hx.2.1]; rfl
    · intro i j
      have := hx.2.2 i j
      unfold negInt
      omega

theorem K_iff : E.K x ↔ E.L x ∧ sumFinInt x = 0 :=
  ⟨fun h => ⟨⟨h.1, h.2.1 ▸ Int.dvd_zero _, h.2.2⟩, h.2.1⟩,
    fun h => ⟨h.1.1, h.2, h.1.2.2⟩⟩

theorem IsCode.ones_mem_L (hE : E.IsCode) : E.L (ones n) :=
  ⟨hE.ones_mem, by rw [sum_ones]; exact Int.dvd_refl _, fun _ _ => rfl⟩

theorem IsCode.four_mem_L (hE : E.IsCode) (hn : n = 4*m) (hx : x ∈ E) :
    E.L (smulInt 4 x) := by
  refine ⟨E.smul_mem _ hx, ?_, fun i j => by unfold smulInt; omega⟩
  obtain ⟨k, hk⟩ := hE.sum_dvd hx
  refine ⟨k, ?_⟩
  have he : (n : Int) = 4*m := by omega
  unfold smulInt
  rw [sumFinInt_mul_left, hk, he, Int.mul_assoc]

theorem multiple_mem_L (E : ModCode m n) (hn : n = 4*m) (x : IntVec n) :
    E.L (smulInt (n : Int) x) := by
  have he : (n : Int) = 4*m := by omega
  refine ⟨?_, ?_, ?_⟩
  · rw [show smulInt (n : Int) x = smulInt 4 (smulInt (m : Int) x) by
      funext i; simp only [smulInt, he, Int.mul_assoc]]
    exact E.smul_mem _ (E.multiple_mem _)
  · unfold smulInt
    rw [sumFinInt_mul_left]
    exact Int.dvd_mul_right _ _
  · intro i j
    unfold smulInt
    rw [he, Int.mul_assoc, Int.mul_assoc]
    omega

/-- Twice a difference of modulus vectors has squared length `2m` in the
scaled pairing, for two distinct indices. -/
def halfDiff (m : Nat) (i j : Fin n) := smulInt (2 * m : Int) (subInt (unitInt i) (unitInt j))

theorem halfDiff_mem_K (E : ModCode m n) (i j : Fin n) : E.K (halfDiff m i j) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [show halfDiff m i j = smulInt 2 (smulInt (m : Int) (subInt (unitInt i) (unitInt j))) by
      funext k; simp only [halfDiff, smulInt, Int.mul_assoc]]
    exact E.smul_mem _ (E.multiple_mem _)
  · unfold halfDiff smulInt
    rw [sumFinInt_mul_left]
    unfold subInt
    rw [sumFinInt_sub, sum_unit, sum_unit]
    simp
  · intro a b
    unfold halfDiff smulInt
    rw [Int.mul_assoc, Int.mul_assoc]
    omega

theorem halfDiff_mem_L (E : ModCode m n) (i j : Fin n) : E.L (halfDiff m i j) :=
  (K_iff.mp (E.halfDiff_mem_K i j)).1

/-- Even-sum part of the full inverse image of the code. -/
def D (E : ModCode m n) (a : IntVec n) : Prop := a ∈ E ∧ sumFinInt a % 2 = 0

theorem IsCode.sum_even_dvd (hE : E.IsCode) (hodd : m%2 = 1) (ha : E.D x) :
    (2*m : Int) ∣ sumFinInt x := by
  obtain ⟨k, hk⟩ := hE.sum_dvd ha.1
  have he := ha.2
  rw [hk, odd_mul_mod_two (by omega)] at he
  refine ⟨k/2, ?_⟩
  rw [hk, Int.mul_comm 2, Int.mul_assoc, show 2 * (k/2) = k by omega]

/-- Every vector in the scaled lattice is a sum of a multiple of the
all-ones vector and twice an even-sum lift. -/
theorem IsCode.L_iff (hE : E.IsCode) (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2 = 1) :
    E.L x ↔ ∃ c : Int, ∃ a : IntVec n, E.D a ∧ x = addInt (smulInt c (ones n)) (smulInt 2 a) := by
  have he : (n : Int) = 4*m := by omega
  constructor
  · intro hx
    let i : Fin n := ⟨0, by omega⟩
    let c := x i
    let a : IntVec n := fun j => (x j - c) / 2
    have hxa : x = addInt (smulInt c (ones n)) (smulInt 2 a) := by
      funext j
      have hp := hx.2.2 j i
      simp only [addInt, smulInt, ones, a, c]
      omega
    refine ⟨c, a, ⟨?_, ?_⟩, hxa⟩
    · apply E.cancel_two hodd
      rw [show smulInt 2 a = subInt x (smulInt c (ones n)) by
        conv => rhs; rw [hxa]
        funext j; simp only [subInt, addInt]; omega]
      exact E.sub_mem hx.1 (E.smul_mem _ hE.ones_mem)
    · obtain ⟨k, hk⟩ := hx.2.1
      have hsum : sumFinInt x = c * n + 2 * sumFinInt a := by
        rw [hxa]
        unfold addInt smulInt
        rw [sumFinInt_add, sumFinInt_mul_left, sumFinInt_mul_left, sum_ones]
      rw [he] at hk hsum
      have : sumFinInt a = 2*m*(k - c) := by grind
      rw [this, Int.mul_assoc]
      omega
  · rintro ⟨c, a, ha, rfl⟩
    apply E.L_subgroup.add_mem (E.L_subgroup.smul_mem c hE.ones_mem_L)
    refine ⟨E.smul_mem _ ha.1, ?_, fun i j => by unfold smulInt; omega⟩
    obtain ⟨k, hk⟩ := hE.sum_even_dvd hodd ha
    refine ⟨k, ?_⟩
    unfold smulInt
    rw [sumFinInt_mul_left, hk, he]
    grind

theorem IsCode.L_integral (hE : E.IsCode) (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2 = 1)
    (hx : E.L x) (hy : E.L y) : (n : Int) ∣ dotI x y := by
  have he : (n : Int) = 4*m := by omega
  obtain ⟨c, a, ha, hxa⟩ := (hE.L_iff hn hm hodd).mp hx
  obtain ⟨d, b, hb, hyb⟩ := (hE.L_iff hn hm hodd).mp hy
  obtain ⟨k, hk⟩ := hy.2.1
  obtain ⟨l, hl⟩ := hE.sum_even_dvd hodd ha
  obtain ⟨t, ht⟩ := hE.orth ha.1 hb.1
  refine ⟨c*k + d*l + t, ?_⟩
  rw [hxa, dotI_add_left, dotI_smul_left, dotI_ones_left, hk, dotI_smul_left, hyb,
    dotI_add_right, dotI_smul_right, dotI_ones_right, hl, dotI_smul_right, ht, he]
  grind

/-- The scaled norm, modulo two, is the common parity of the coordinates. -/
theorem IsCode.norm_parity (hE : E.IsCode) (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2 = 1)
    (hx : E.L x) {t : Int} (ht : dotI x x = n*t) (i : Fin n) : t%2 = x i%2 := by
  obtain ⟨c, a, ha, hxa⟩ := (hE.L_iff hn hm hodd).mp hx
  obtain ⟨k, hk⟩ := hE.sum_even_dvd hodd ha
  obtain ⟨l, hl⟩ := hE.orth ha.1 ha.1
  have hl0 := dotI_self_mod_two a
  rw [hl, odd_mul_mod_two (by omega), ha.2] at hl0
  have he : (n : Int) = 4*m := by omega
  have hnorm : t = c*c + 2*c*k + l := by
    apply Int.eq_of_mul_eq_mul_left (show (n : Int) ≠ 0 by omega)
    rw [← ht, hxa, dotI_add_left, dotI_add_right, dotI_add_right,
      dotI_smul_left, dotI_smul_left, dotI_smul_left, dotI_smul_left,
      dotI_smul_right, dotI_smul_right, dotI_smul_right, dotI_smul_right,
      dotI_ones_left, dotI_ones_left, dotI_ones_right, sum_ones, hk, hl, he]
    grind
  have hsq : c*c%2 = c%2 := by
    rw [Int.mul_emod]
    rcases show c%2 = 0 ∨ c%2 = 1 by omega with h | h <;> rw [h] <;> decide
  rw [hnorm, hxa, Int.mul_assoc 2]
  simp only [addInt, smulInt, ones]
  omega

end ModCode

theorem IsRow.mem_L (hx : IsRow E x) : E.L x := by
  refine ⟨hx.1, ?_, hx.2.1.constParity⟩
  rcases hx.2.2 with he | rfl | rfl
  · rw [he]; exact Int.dvd_zero _
  · rw [sum_ones]; exact Int.dvd_refl _
  · unfold negInt
    rw [sumFinInt_neg, sum_ones, Int.dvd_neg]
    exact Int.dvd_refl _

end FJ.Combinatorics.PartialHadamards
