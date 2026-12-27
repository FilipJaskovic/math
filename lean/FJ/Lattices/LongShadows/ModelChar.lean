import FJ.Lattices.LongShadows.ModelNorm

/-!
# The characteristic class of the model

For x in doubled coordinates characteristic parity is the congruence
`x² - 2 W·x ≡ 0 (mod 8)`.  The masks give `(W-x)² ≥ 11`.  Parity
improves this to 15, with equality at the origin.
-/

namespace FJ.Lattices.LongShadows.IntLattice.Model

/-- Characteristic parity on a doubled coordinate vector. -/
def Parity (x : IntVec 23) : Prop := (ip x x - 2 * ip W x) % 8 = 0

theorem parity_zero : Parity (zeroInt 23) := by
  unfold Parity
  rw [ip_zero, ip_zero]
  decide

theorem parity_add {x y : IntVec 23} (hx : Parity x) (hy : Parity y) (hi : ip x y % 4 = 0) :
    Parity (addInt x y) := by
  unfold Parity at *
  rw [ip_add_self, ip_add]
  omega

theorem parity_neg {x : IntVec 23} (hx : Parity x) (hi : ip x x % 4 = 0) :
    Parity (negInt x) := by
  unfold Parity at *
  rw [ip_neg, ip_neg, ip_comm, ip_neg]
  omega

theorem parity_sub {x y : IntVec 23} (hx : Parity x) (hy : Parity y)
    (hi : ip x y % 4 = 0) (hj : ip y y % 4 = 0) : Parity (subInt x y) := by
  unfold Parity at *
  rw [ip_sub_self, ip_sub]
  omega

theorem sq_mod_two (x : Int) : x * x % 2 = x % 2 := by
  rw [Int.mul_emod]
  by_cases h : x % 2 = 0
  · rw [h]; decide
  · rw [show x % 2 = 1 by omega]; decide

/-- The extra parity in the integer coset is the sum of the two
last syndrome bits. -/
theorem integer_parity (x : IntVec 23) :
    (ip x x - ip W x) % 2 = (ip (row 3) x + ip (row 4) x) % 2 := by
  have he : ∀ j, (1 - W j) % 2 = (row 3 j + row 4 j) % 2 := by decide
  unfold ip
  rw [← sumFinInt_sub, ← sumFinInt_add]
  apply sum_mod_congr
  intro i
  have hs := sq_mod_two (x i)
  have hc := mul_mod_congr (b := x i) (he i) rfl
  rw [Int.sub_mul, Int.add_mul, Int.one_mul] at hc
  omega

theorem kernel_parity {x : IntVec 23} (hx : Kernel x) : Parity (smulInt 2 x) := by
  have h := integer_parity x
  have := hx 3
  have := hx 4
  unfold Parity
  rw [ip_smul_self, ip_smul]
  omega

theorem gen_parity : ∀ i, Parity (gen i) := by
  unfold Parity
  decide

theorem block_parity {x : IntVec 23} (hx : Block x) : Parity x := by
  let S := fun y => Block y ∧ Parity y
  have hS : IsIntSubgroup S := by
    constructor
    · exact ⟨block_subgroup.zero_mem, parity_zero⟩
    · intro u v hu hv
      exact ⟨block_subgroup.add_mem hu.1 hv.1,
        parity_add hu.2 hv.2 (block_integral hu.1 hv.1)⟩
    · intro u hu
      exact ⟨block_subgroup.neg_mem hu.1, parity_neg hu.2 (block_integral hu.1 hu.1)⟩
  have hs := block_generated hS
    (fun y hy => ⟨(block_double_iff y).mpr hy, kernel_parity hy⟩)
    (fun i => ⟨gen_block i, gen_parity i⟩)
  exact (hs x hx).2

private theorem mask_distance : ∀ h, h ≠ 0 → 11 ≤ weight (subInt W (maskWord h)) := by
  decide +kernel

/-- An even lift cannot agree with W on the first eight, since the
sum of those coordinates of W is two and that of the lift is a
multiple of four. -/
private theorem even_discrepancy {x : IntVec 23} (hx : Block x) (he : ∀ i, x i % 2 = 0) :
    ∃ i, (W i - x i) % 2 = 0 ∧ W i - x i ≠ 0 := by
  apply Classical.byContradiction
  intro h
  have hc : ∀ i, row 3 i ≠ 0 → W i % 2 = 0 := by decide
  have hs : ip (row 3) x = ip (row 3) W := by
    apply sumFinInt_congr
    intro i
    by_cases hz : row 3 i = 0
    · rw [hz, Int.zero_mul, Int.zero_mul]
    · have hp := hc i hz
      have := he i
      have heq : x i = W i := by
        apply Classical.byContradiction
        intro hne
        exact h ⟨i, by omega, by omega⟩
      rw [heq]
  obtain ⟨y, rfl⟩ := is_double he
  have hh := (block_double_iff _).mp hx 3
  rw [ip_smul, show ip (row 3) W = 2 by decide] at hs
  omega

theorem block_distance {x : IntVec 23} (hx : Block x) :
    11 ≤ ip (subInt W x) (subInt W x) := by
  obtain ⟨h, hm⟩ := mask_word hx.1
  by_cases hz : h = 0
  · subst h
    have he (i) : x i % 2 = 0 := by rw [hm, mask_word_zero, Int.zero_emod]
    obtain ⟨j, hj, hn⟩ := even_discrepancy hx he
    have hw : weight (subInt W x) = weight W := by
      apply weight_congr
      intro i
      have := he i
      unfold subInt
      omega
    have hb := weight_bound_extra (subInt W x) j hj hn
    rw [hw, show weight W = 7 by decide] at hb
    exact hb
  · have hw : weight (subInt W x) = weight (subInt W (maskWord h)) := by
      apply weight_congr
      intro i
      have := hm i
      unfold subInt
      omega
    have hb := weight_bound (subInt W x)
    rw [hw] at hb
    exact Int.le_trans (mask_distance h hz) hb

theorem block_shortest {x : IntVec 23} (hx : Block x) :
    2 * ip W x ≤ ip x x := by
  have hd := block_distance hx
  rw [ip_sub_self, W_norm] at hd
  have hp := block_parity hx
  unfold Parity at hp
  omega

end FJ.Lattices.LongShadows.IntLattice.Model
