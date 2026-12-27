import FJ.Combinatorics.PartialHadamards.AffineProjection
import FJ.Combinatorics.PartialHadamards.PairedLetters

/-!
# Lifting the line congruences to integer equations

Parity doubles the available modulus. On an old line only three pairs
of integer sums are possible. On a new line the comparison of the scaled
first projection with the number of incident distinguished lines is exact.
-/

namespace FJ.Combinatorics.PartialHadamards.Affine

open FJ.Lattices.LongShadows Paired

variable {m r ν : Nat}

theorem even_sum_sub_length {α : Type} (l : List α) (F : α → Int)
    (h : ∀ i ∈ l, F i % 2 = 1) : 2 ∣ sumListInt (l.map F) - (l.length : Int) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have h₀ := h i List.mem_cons_self
    have := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    rw [List.map_cons, sumListInt_cons, List.length_cons]
    omega

namespace Params

variable (A : Params m r ν)
include A

theorem lift_even {d : Int} (h : (m : Int) ∣ d) (he : 2 ∣ d) :
    (r : Int) * r + 1 ∣ d := by
  obtain ⟨k, rfl⟩ := he
  rw [A.square_int]
  exact Int.mul_dvd_mul_left 2 (A.root.cancel_two h)

theorem line_values {d : Int} (hlo : -((r : Int)*r) ≤ d) (hhi : d ≤ (r : Int)*r)
    (h : (m : Int) ∣ d - r) (he : 2 ∣ d - r) :
    d = (r : Int) ∨ d = r - ((r : Int)*r+1) := by
  have hr : (3 : Int) ≤ r := by have := A.hr; omega
  have hsq := Int.mul_nonneg (show 0 ≤ (r : Int) by omega) (show 0 ≤ (r : Int)-1 by omega)
  have hp : 0 ≤ (r : Int)*r+1 := by grind
  obtain ⟨k, hk⟩ := A.lift_even h he
  have hk₁ : k < 1 := by
    apply Int.lt_of_not_ge
    intro hn
    have := Int.mul_le_mul_of_nonneg_left hn hp
    grind
  have hk₂ : -2 < k := by
    apply Int.lt_of_not_ge
    intro hn
    have := Int.mul_le_mul_of_nonneg_left hn hp
    grind
  rcases show k = 0 ∨ k = -1 by omega with h₀ | h₀
  · left; rw [h₀, Int.mul_zero] at hk; omega
  · right; rw [h₀, Int.mul_neg_one] at hk; omega

/-- All possible sums of the two integer coordinates on one old line. -/
theorem line_types {a b : Int}
    (h₁ : -(r : Int) ≤ a + b ∧ a + b ≤ r)
    (h₂ : -(r : Int) ≤ a - b ∧ a - b ≤ r)
    (h : (m : Int) ∣ a - r*b - r) (he : 2 ∣ a - r*b - r) :
    (a = r ∧ b = 0) ∨ (a = 0 ∧ b = -1) ∨ (a = -1 ∧ b = (r : Int)-1) := by
  have hr : (3 : Int) ≤ r := by have := A.hr; omega
  have h₀ : 0 ≤ (r : Int) - 1 := by omega
  have hlo : -((r : Int)*r) ≤ a - r*b := by
    have := Int.mul_nonneg h₀ (show 0 ≤ (r : Int) - b by omega)
    grind
  have hhi : a - r*b ≤ (r : Int)*r := by
    have := Int.mul_nonneg h₀ (show 0 ≤ (r : Int) + b by omega)
    grind
  rcases A.line_values hlo hhi h he with h' | h'
  · have hb : -1 ≤ b := by
      by_cases hlt : b ≤ -2
      · have := Int.mul_le_mul_of_nonneg_left hlt (show 0 ≤ (r : Int) by omega)
        grind
      · omega
    have hb' : b ≤ 0 := by
      by_cases hgt : 1 ≤ b
      · have := Int.mul_le_mul_of_nonneg_left hgt (show 0 ≤ (r : Int) by omega)
        grind
      · omega
    rcases show b = 0 ∨ b = -1 by omega with rfl | rfl
    · simp at h'; exact Or.inl ⟨h', rfl⟩
    · right; left; refine ⟨?_, rfl⟩; grind
  · have hb : (r : Int) - 1 ≤ b := by
      by_cases hlt : b ≤ (r : Int) - 2
      · have := Int.mul_le_mul_of_nonneg_left hlt h₀
        grind
      · omega
    have hb' : b < (r : Int) := by
      by_cases hgt : (r : Int) ≤ b
      · have := Int.mul_le_mul_of_nonneg_left hgt (show 0 ≤ (r : Int) by omega)
        grind
      · omega
    have heq : b = (r : Int) - 1 := by omega
    exact Or.inr (Or.inr ⟨by grind, heq⟩)

/-- The bound on a scaled difference is strictly smaller than the doubled modulus. -/
theorem small_scaled {c d j : Int}
    (hc : -(r : Int) ≤ c ∧ c ≤ r) (hd : -(r : Int) ≤ d ∧ d ≤ r)
    (hj : -(K r : Int) ≤ j ∧ j ≤ K r) (he : 2 ∣ d-c-2*j)
    (h : (m : Int) ∣ d-c-2*j) : d-c = 2*j := by
  have hr : (3 : Int) ≤ r := by have := A.hr; omega
  have hsize := Int.mul_le_mul_of_nonneg_right hr (show 0 ≤ (r : Int) by omega)
  have := A.split
  have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (A.lift_even h he) (by omega)
  omega

end Params

end FJ.Combinatorics.PartialHadamards.Affine
