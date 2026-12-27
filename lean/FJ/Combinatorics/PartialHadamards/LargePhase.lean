import FJ.Combinatorics.PartialHadamards.LargeCore

/-!
# The second core test

Reduction modulo three leaves three free coordinates. For every nonzero
solution, the transform already takes unequal values at two nonzero
coordinates among 1, 5, 11, and 17. This rules out any scale divisible
by three, in particular both scales in Lemma 12.1(2).
-/

namespace FJ.Combinatorics.PartialHadamards.Large

open FJ.Lattices.LongShadows Slices OuterDesign.Separation

/-- Row combinations giving the pivot equations on the selected columns. -/
private def pivot (i j : Fin 27) : Int :=
  match i.val with
  | 1  => [-3,1,0,-1,0,1,-1,1,1,1,1,-1,1,0,-1,0,0,0,0,0,0,0,0,0,0,0,0][j.val]
  | 2  => [0,0,0,1,-1,1,1,-1,0,0,1,0,-1,0,-1,0,0,0,0,0,0,0,0,0,0,0,0][j.val]
  | 4  => [-1,1,1,1,-1,1,0,1,0,0,-1,0,-1,0,-1,0,0,0,0,0,0,0,0,0,0,0,0][j.val]
  | 5  => [-1,0,0,0,0,1,1,0,-1,-1,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0][j.val]
  | 6  => [5,1,-1,-1,1,-1,-1,-1,0,-1,-1,0,-1,0,1,0,0,0,0,0,0,0,0,0,0,0,0][j.val]
  | 8  => [-3,-1,1,0,0,0,1,1,0,1,-1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0][j.val]
  | 9  => [-2,0,-1,0,1,1,0,0,-1,1,1,-1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0][j.val]
  | 11 => [-1,0,-1,1,1,-1,1,1,-1,-1,-1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0][j.val]
  | 12 => [1,-1,1,1,1,-1,-1,0,1,-1,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0][j.val]
  | 17 => [0,-1,1,1,-1,1,-1,-1,0,1,-1,1,-1,0,1,0,0,0,0,0,0,0,0,0,0,0,0][j.val]
  | 19 => [0,-1,1,-1,1,1,-1,0,-1,-1,0,0,1,0,1,0,0,0,0,0,0,0,0,0,0,0,0][j.val]
  | 20 => [2,0,0,-1,1,0,1,-1,-1,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0][j.val]
  | 25 => [-1,1,0,-1,-1,-1,1,0,1,1,0,-1,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0][j.val]
  | _ => 0

private def a (i : Fin 27) : Int :=
  [0,1,1,0,0,1,1,0,0,0,0,1,0,0,0,0,0,1,0,0,-1,1,0,0,0,0,0][i.val]

private def b (i : Fin 27) : Int :=
  [0,-1,0,0,1,-1,1,0,0,1,0,1,1,0,0,0,0,1,0,-1,-1,0,0,1,0,0,0][i.val]

private def c (i : Fin 27) : Int :=
  [0,-1,1,0,-1,1,1,0,1,0,0,0,-1,0,0,0,0,1,0,0,1,0,0,0,0,-1,1][i.val]

private def equation (i : Fin 27) :=
  subInt (unitInt i) (addInt (smulInt (a i) (unitInt 21))
    (addInt (smulInt (b i) (unitInt 23)) (smulInt (c i) (unitInt 26))))

set_option maxHeartbeats 4000000 in
private theorem pivot_ok : ∀ i, T i → sumFinInt (pivot i) = 0 ∧
    ∀ j, T j → (3 : Int) ∣ linCombInt (pivot i) G.Q j - equation i j := by
  decide +kernel

private def solution (x y z : Fin 3) (i : Fin 27) : Int :=
  if T i then trit (digit (a i * trit x + b i * trit y + c i * trit z)) else 0

private def probe (i : Fin 4) : Fin 27 := [1,5,11,17][i.val]

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 5000000 in
private theorem check : ∀ x y z : Fin 3,
    let v := solution x y z
    (∀ i, v i = 0) ∨ ∃ i j : Fin 4, v (probe i) ≠ 0 ∧ v (probe j) ≠ 0 ∧
      dotI (G.Q (probe i)) v ≠ dotI (G.Q (probe j)) v := by
  decide +kernel

private theorem determined {v : IntVec 27} (hv : Supported T v)
    (ht : ∀ i, Ternary 1 (v i)) {d : Int} (hd : ∀ i, (3 : Int) ∣ dotI (G.Q i) v - d) :
    v = solution (digit (v 21)) (digit (v 23)) (digit (v 26)) := by
  funext i
  by_cases hi : T i
  · obtain ⟨hs, hp⟩ := pivot_ok i hi
    have hu : (3 : Int) ∣ dotI (linCombInt (pivot i) G.Q) v := by
      have hh : (3 : Int) ∣ sumFinInt (fun j => pivot i j * (dotI (G.Q j) v - d)) :=
        sum_dvd fun j => Int.dvd_mul_of_dvd_right (hd j)
      simp only [Int.mul_sub, sumFinInt_sub, sumFinInt_mul_right, hs, Int.zero_mul, Int.sub_zero] at hh
      rw [dotI_linComb_left]
      exact hh
    have he : (3 : Int) ∣ dotI (linCombInt (pivot i) G.Q) v - dotI (equation i) v := by
      rw [← dotI_sub_left]
      apply sum_dvd
      intro j
      by_cases hj : T j
      · exact Int.dvd_mul_of_dvd_left (hp j hj)
      · rw [hv j hj, Int.mul_zero]
        exact Int.dvd_zero _
    have h := Int.dvd_sub hu he
    rw [show ∀ m n : Int, m - (m - n) = n by intros; omega] at h
    simp only [equation, dotI_sub_left, dotI_add_left, dotI_smul_left, dotI_unit_left] at h
    have ht' := ht i
    unfold Ternary Sign at ht'
    rw [solution, if_pos hi, trit_digit (ht 21), trit_digit (ht 23), trit_digit (ht 26)]
    simp only [trit, digit]
    omega
  · rw [solution, if_neg hi, hv i hi]

/-- A ternary vector supported on the selected columns is zero if its
transform is constant modulo three and constant on its support with
the same constant. -/
theorem core_two {v : IntVec 27} (hv : Supported T v) (ht : ∀ i, Ternary 1 (v i))
    {d : Int} (hd : ∀ i, (3 : Int) ∣ dotI (G.Q i) v - d)
    (hs : ∀ i, v i ≠ 0 → dotI (G.Q i) v = d) : v = zeroInt 27 := by
  have hc := check (digit (v 21)) (digit (v 23)) (digit (v 26))
  rw [← determined hv ht hd] at hc
  rcases hc with h | ⟨i, j, hi, hj, hne⟩
  · exact funext h
  · exact (hne ((hs _ hi).trans (hs _ hj).symm)).elim

end FJ.Combinatorics.PartialHadamards.Large
