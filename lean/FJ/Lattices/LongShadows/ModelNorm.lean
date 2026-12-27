import FJ.Lattices.LongShadows.ModelKernel

/-!
# The minimum of the rank-23 model

The 32 mask words give lower bounds valid for arbitrary lifts.  The two
words of weight eight require an additional nonzero coordinate off the
mask, by pairing with the opposite generator.  For the zero word, two
distinct nonzero columns can never sum to zero.
-/

namespace FJ.Lattices.LongShadows.IntLattice.Model

variable {n : Nat}

theorem sum_le {f g : Fin n → Int} (h : ∀ i, f i ≤ g i) :
    sumFinInt f ≤ sumFinInt g := by
  unfold sumFinInt
  induction List.finRange n with
  | nil => exact Int.le_refl _
  | cons i l ih =>
    simp only [List.map_cons, sumListInt_cons]
    exact Int.add_le_add (h i) ih

theorem ip_nonneg (x : IntVec n) : 0 ≤ ip x x := by
  have he : sumFinInt (fun _ : Fin n => (0 : Int)) = 0 := sumFinInt_zero _ fun _ => rfl
  rw [← he]
  exact sum_le fun i => int_sq_nonneg (x i)

private theorem ip_remove (x : IntVec n) (i : Fin n) :
    let y := subInt x (smulInt (x i) (unitInt i))
    ip y y = ip x x - x i * x i := by
  dsimp only
  rw [ip_sub_self, ip_smul_self, ip_unit_self, ip_smul, ip_unit, Int.mul_one]
  omega

theorem ip_coord_le (x : IntVec n) (i : Fin n) : x i * x i ≤ ip x x := by
  have h := ip_nonneg (subInt x (smulInt (x i) (unitInt i)))
  rw [ip_remove] at h
  omega

theorem ip_eq_zero {x : IntVec n} (hx : ip x x = 0) : x = zeroInt n := by
  funext i
  apply Classical.byContradiction
  intro hi
  have := int_sq_pos (x := x i) hi
  have := ip_coord_le x i
  omega

private theorem large_square {a : Int} (h : 2 ≤ a ∨ a ≤ -2) : 4 ≤ a * a := by
  rcases h with ha | ha
  · have := Int.mul_le_mul_of_nonneg_left ha (show 0 ≤ a by omega)
    rw [Int.mul_comm a 2] at this
    omega
  · have := Int.mul_le_mul_of_nonneg_left (show 2 ≤ -a by omega) (show 0 ≤ -a by omega)
    rw [Int.neg_mul_neg, Int.mul_comm (-a) 2] at this
    omega

private theorem small_remove {x : IntVec n} (h : ip x x ≤ 2) (i : Fin n) (hi : x i ≠ 0) :
    ∃ y, y i = 0 ∧ ip y y + 1 = ip x x ∧ ∀ z, ip z x % 2 = (ip z y + z i) % 2 := by
  have hsmall : x i = 1 ∨ x i = -1 := by
    have := ip_coord_le x i
    apply Classical.byContradiction
    intro he
    have := large_square (a := x i) (by omega)
    omega
  refine ⟨subInt x (smulInt (x i) (unitInt i)), ?_, ?_, ?_⟩
  · simp [subInt, smulInt, unitInt]
  · rw [ip_remove]
    rcases hsmall with h1 | h1 <;> rw [h1] <;> omega
  · intro z
    rw [ip_sub, ip_smul, ip_unit]
    rcases hsmall with h1 | h1 <;> rw [h1] <;> omega

theorem nz_coord {x : IntVec n} (h : x ≠ zeroInt n) : ∃ i, x i ≠ 0 := by
  apply Classical.byContradiction
  intro he
  exact h (funext fun i => Classical.byContradiction fun hi => he ⟨i, hi⟩)

theorem kernel_min {x : IntVec 23} (hx : Kernel x) (hne : x ≠ zeroInt 23) :
    3 ≤ ip x x := by
  apply Classical.byContradiction
  intro h
  obtain ⟨i, hi⟩ := nz_coord hne
  obtain ⟨y, hyi, hyn, hy⟩ := small_remove (by omega) i hi
  have hyne : y ≠ zeroInt 23 := by
    intro hz
    obtain ⟨k, hk⟩ := (by decide : ∀ j, ∃ k, row k j = 1) i
    have hpar := hy (row k)
    rw [hz, ip_zero, hk, hx k] at hpar
    contradiction
  obtain ⟨j, hj⟩ := nz_coord hyne
  obtain ⟨z, _, hzn, hz⟩ := small_remove (by omega) j hj
  have hzero := ip_eq_zero (x := z) (by have := ip_nonneg z; omega)
  have hc : ∀ i j, i ≠ j → ∃ k, (row k i + row k j) % 2 = 1 := by decide
  obtain ⟨k, hk⟩ := hc i j (fun he => hj (he ▸ hyi))
  have h1 := hy (row k)
  have h2 := hz (row k)
  rw [hzero, ip_zero] at h2
  rw [hx k] at h1
  omega

/-- An integer lift of a binary check word. -/
def coefficients (h : Fin 32) (i : Fin 5) : Int :=
  if h.val.testBit i.val then 1 else 0

def maskWord (h : Fin 32) : IntVec 23 := linCombInt (coefficients h) row

private def bit (z : Int) : Fin 2 := ⟨(z % 2).toNat, by omega⟩

private theorem bit_cast (z : Int) : ((bit z).val : Int) = z % 2 := by
  simp only [bit]
  omega

private theorem word_surj :
    ∀ a b c d e : Fin 2, ∃ h, coefficients h 0 = a.val ∧ coefficients h 1 = b.val ∧
      coefficients h 2 = c.val ∧ coefficients h 3 = d.val ∧ coefficients h 4 = e.val := by
  decide +kernel

theorem mask_word {x : IntVec 23} (hx : Mask x) :
    ∃ h, ∀ j, x j % 2 = maskWord h j % 2 := by
  let c : IntVec 5 := fun i => x (pivot i)
  obtain ⟨h, h0, h1, h2, h3, h4⟩ :=
    word_surj (bit (c 0)) (bit (c 1)) (bit (c 2)) (bit (c 3)) (bit (c 4))
  rw [bit_cast] at h0 h1 h2 h3 h4
  have he : ∀ i, coefficients h i = c i % 2 := by
    intro i
    have hf : ∀ i : Fin 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide
    rcases hf i with rfl | rfl | rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
  refine ⟨h, fun j => ?_⟩
  rw [mask_formula hx]
  unfold maskWord linCombInt
  apply sum_mod_congr
  intro i
  apply mul_mod_congr _ rfl
  rw [he, Int.emod_emod]

def weight (x : IntVec n) : Int := sumFinInt fun i => x i % 2

theorem weight_congr {x y : IntVec n} (h : ∀ i, x i % 2 = y i % 2) :
    weight x = weight y := sumFinInt_congr h

theorem weight_bound (x : IntVec n) : weight x ≤ ip x x := by
  apply sum_le
  intro i
  by_cases h : x i = 0
  · rw [h]; decide
  · have := int_sq_pos h
    omega

theorem weight_bound_extra (x : IntVec n) (i : Fin n) (hi : x i % 2 = 0) (hne : x i ≠ 0) :
    weight x + 4 ≤ ip x x := by
  have h : sumFinInt (fun j => if j = i then (4 : Int) else 0) = 4 :=
    sumFinInt_single i (fun _ => 4)
  unfold weight
  rw [← h, ← sumFinInt_add]
  apply sum_le
  intro j
  by_cases he : j = i
  · subst j
    rw [if_pos rfl, hi]
    have := large_square (a := x i) (by omega)
    omega
  · rw [if_neg he, Int.add_zero]
    by_cases hz : x j = 0
    · rw [hz]; decide
    · have := int_sq_pos hz
      omega

private theorem mask_weights : ∀ h, h = 0 ∨ h = 8 ∨ h = 16 ∨ 12 ≤ weight (maskWord h) := by
  decide +kernel

theorem mask_word_zero : ∀ j, maskWord 0 j = 0 := by decide

private theorem weight_eight : weight (maskWord 8) = 8 ∧ weight (maskWord 16) = 8 := by decide

private theorem opposite : ∀ h : Fin 32, h = 8 ∨ h = 16 →
    ∃ i, maskWord h (mark i) % 2 = 1 ∧
      ∀ j, row i j ≠ 0 → maskWord h j % 2 = 0 := by decide

private theorem off_mask {x : IntVec 23} (hx : Block x) {h : Fin 32}
    (hm : ∀ j, x j % 2 = maskWord h j % 2) (hs : h = 8 ∨ h = 16) :
    ∃ j, x j % 2 = 0 ∧ x j ≠ 0 := by
  obtain ⟨i, hi, hrow⟩ := opposite h hs
  apply Classical.byContradiction
  intro he
  have hz : ip (row i) x = 0 := by
    apply sumFinInt_zero
    intro j
    by_cases hj : row i j = 0
    · rw [hj, Int.zero_mul]
    · have hxj : x j = 0 := Classical.byContradiction fun hne =>
        he ⟨j, (hm j).trans (hrow j hj), hne⟩
      rw [hxj, Int.mul_zero]
  have hg := hx.2 i
  unfold gen at hg
  rw [ip_comm, ip_sub, ip_smul, ip_unit, ip_comm x (row i), hz] at hg
  have := (hm (mark i)).trans hi
  omega

theorem block_min {x : IntVec 23} (hx : Block x) (hne : x ≠ zeroInt 23) :
    12 ≤ ip x x := by
  obtain ⟨h, hm⟩ := mask_word hx.1
  have hw := weight_congr hm
  have he (hs : h = 8 ∨ h = 16) : 12 ≤ ip x x := by
    obtain ⟨i, hi, hn⟩ := off_mask hx hm hs
    have := weight_bound_extra x i hi hn
    have hh : weight (maskWord h) = 8 := by
      rcases hs with rfl | rfl
      · exact weight_eight.1
      · exact weight_eight.2
    omega
  rcases mask_weights h with rfl | h8 | h16 | h12
  · obtain ⟨y, rfl⟩ := is_double (x := x) (fun j => by rw [hm, mask_word_zero, Int.zero_emod])
    have hy : y ≠ zeroInt 23 := by
      intro hz
      apply hne
      rw [hz]
      funext i
      simp [zeroInt, smulInt]
    have := kernel_min ((block_double_iff _).mp hx) hy
    rw [ip_smul_self]
    omega
  · exact he (.inl h8)
  · exact he (.inr h16)
  · have := weight_bound x
    omega

end FJ.Lattices.LongShadows.IntLattice.Model
