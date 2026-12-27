import FJ.Combinatorics.PartialHadamards.TwentyCode

/-!
# Minimum odd lift of the width-twenty start

For a putative lift of square five, one half has odd sum divisible by
five. Its square is already at least five, so the other half vanishes.
The remaining entries must be constant on each triple. This is impossible
modulo three. A norm-fifteen witness can be oriented for any first mark.
-/

namespace FJ.Combinatorics.PartialHadamards.Twenty

open FJ.Lattices.LongShadows

private theorem sq_nonneg {n : Nat} (x : IntVec n) : 0 ≤ dotI x x := by
  rw [dotI_std]
  exact (IntLattice.stdLattice n).normI_nonneg _

private theorem eq_zero_of_sq {n : Nat} {x : IntVec n} (h : dotI x x = 0) : x = zeroInt n := by
  rw [dotI_std] at h
  exact ((IntLattice.stdLattice n).normI_eq_zero_iff _).mp h

private theorem sum_bound {n : Nat} (x : IntVec n) :
    -dotI x x ≤ sumFinInt x ∧ sumFinInt x ≤ dotI x x := by
  have aux : ∀ l : List (Fin n),
      -sumListInt (l.map fun i => x i * x i) ≤ sumListInt (l.map x) ∧
       sumListInt (l.map x) ≤ sumListInt (l.map fun i => x i * x i) := by
    intro l
    induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.map_cons, sumListInt_cons]
      have h₁ : 0 ≤ x i * (x i - 1) := by
        rcases Int.le_total (x i) 0 with h | h
        · exact Int.mul_nonneg_of_nonpos_of_nonpos h (by omega)
        by_cases h' : x i = 0
        · rw [h']; decide
        exact Int.mul_nonneg h (by omega)
      have h₂ : 0 ≤ x i * (x i + 1) := by
        by_cases h : 0 ≤ x i
        · exact Int.mul_nonneg h (by omega)
        exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      rw [Int.mul_sub, Int.mul_one] at h₁
      rw [Int.mul_add, Int.mul_one] at h₂
      omega
  exact aux (List.finRange n)

private theorem small_coord {x : IntVec 10} (h : dotI x x = 5) (i : Fin 10) :
    -2 ≤ x i ∧ x i ≤ 2 := by
  have h₁ := sq_nonneg (addInt x (smulInt 2 (unitInt i)))
  have h₂ := sq_nonneg (subInt x (smulInt 2 (unitInt i)))
  simp only [dotI_add_left, dotI_sub_left, dotI_add_right, dotI_sub_right, dotI_smul_left,
    dotI_smul_right, dotI_unit_left, dotI_unit_right, h] at h₁ h₂
  simp only [addInt, subInt, smulInt, unitInt] at h₁ h₂
  omega

private theorem no_single_half (x : IntVec 10) (hn : dotI x x = 5)
    (hc : ∀ g j, 5 ∣ x (slot g j) - x (slot g 0)) : False := by
  have he : ∀ g j, x (slot g j) = x (slot g 0) := by
    intro g j
    have := small_coord hn (slot g j)
    have := small_coord hn (slot g 0)
    have := hc g j
    omega
  have h0 := small_coord hn 0
  have h : 3 ∣ 5 - x 0 * x 0 := by
    rw [← hn, dotI, sum10, sum3]
    simp only [block, sum3, he]
    omega
  rcases show x 0 = -2 ∨ x 0 = -1 ∨ x 0 = 0 ∨ x 0 = 1 ∨ x 0 = 2 by omega with
    h' | h' | h' | h' | h' <;> rw [h'] at h <;> omega

theorem initial_no_five {x : Row} (hx : initial.IsOddLift x) : dotI x x ≠ 5 := by
  intro hn
  let l := Paired.left (ν := 10) x
  let r := Paired.right (ν := 10) x
  have hsum : (sumFinInt l + sumFinInt r) % 2 = 1 := by rw [← Paired.sum_split]; exact hx.2
  have hdiv : 5 ∣ sumFinInt l + sumFinInt r := by
    rw [← Paired.sum_split]
    exact initial_code.sum_dvd hx.1
  have hdiv' : 5 ∣ sumFinInt l - sumFinInt r := by
    rw [← old_dot]
    exact initial_code.orth old_mem hx.1
  have hs : dotI l l + dotI r r = 5 := by rw [← Paired.dot_split]; exact hn
  have hl := sum_bound l
  have hr := sum_bound r
  have hc : ∀ g j, 5 ∣ (2 * l (slot g j) - r (slot g j)) - (2 * l (slot g 0) - r (slot g 0)) :=
    fun g j => (mem_initial.mp hx.1).2.2.1 g j 0
  rcases show dotI l l = 5 ∨ dotI r r = 5 by omega with h | h
  · have hzero : r = zeroInt 10 := eq_zero_of_sq (by omega)
    apply no_single_half l h
    intro g j
    have hh := hc g j
    rw [hzero] at hh
    unfold zeroInt at hh
    omega
  · have hzero : l = zeroInt 10 := eq_zero_of_sq (by omega)
    apply no_single_half r h
    intro g j
    have hh := hc g j
    rw [hzero] at hh
    unfold zeroInt at hh
    omega

/-- Only the last triple is occupied. Rotate it so the selected coordinate
has vanishing second residue. -/
def witness (j : Fin 3) : Row :=
  Paired.join
    (fill (fun _ => j) (-2) (fun g i =>
      if g = 2 then (if i = 0 then -1 else if i = 1 then -2 else 0) else 0))
    (fill (fun _ => j) (-1) (fun g i =>
      if g = 2 then (if i = 0 then 2 else if i = 1 then 0 else -1) else 0))

theorem witness_sum (j : Fin 3) : sumFinInt (witness j) = -5 := by
  revert j
  decide

theorem witness_norm (j : Fin 3) : dotI (witness j) (witness j) = 15 := by
  revert j
  decide

theorem witness_lift (j : Fin 3) : initial.IsOddLift (witness j) := by
  refine ⟨rho_kernel.mpr ?_, by rw [witness_sum]; decide⟩
  revert j
  decide

theorem initial_mu : initial.mu = 15 := by
  obtain ⟨⟨x, hx, hn⟩, hmin⟩ := initial.mu_spec rfl (by decide) (by decide)
  have := initial_no_five hx
  have := initial_code.mu_add rfl (by decide) (by decide)
  have hh := hmin _ (witness_lift 0)
  rw [witness_norm] at hh
  omega

theorem initial_d : initial.d = 1 := by
  rw [ModCode.d, initial_mu]

end FJ.Combinatorics.PartialHadamards.Twenty
