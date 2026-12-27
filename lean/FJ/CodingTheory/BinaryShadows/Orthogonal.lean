import FJ.CodingTheory.BinaryShadows.OrthogonalCovering
import FJ.CodingTheory.BinaryShadows.OrthogonalReduction

/-!
Sharp shadow bounds for arbitrary binary self-orthogonal codes.
A length-four repetition summand contributes one to the covering radius
of the dual but zero to the shadow minimum. Thus the shadow equality case
has zero defect, even after the defect term is retained in the inequality.
-/
namespace FJ.BinaryShadows

open Classical
noncomputable section

variable {n : Nat} {C : Code n}

namespace SelfOrthogonal

/-- At the original radius threshold even a self-orthogonal code must be a
sum of shorter Golay codes. -/
theorem coveringRadius_golay_iff (h : SelfOrthogonal C)
    (red : ∀ c, C c → weight c ≠ 2) :
    22 * coveringRadius (perp C) = 7 * n ↔ ∃ k, Equivalent C (GolaySum k) := by
  constructor
  · intro heq
    have := h.coveringRadius_bound red
    obtain ⟨k, b, e⟩ := (h.coveringRadius_eq_iff red).mp (by omega)
    have hd := (equivalent_golayRepSum_properties e).2.2.2.1
    have h0 : b = 0 := by omega
    subst b
    exact ⟨k, e⟩
  · rintro ⟨k, e⟩
    have hh := (h.coveringRadius_eq_iff red).mpr ⟨k, 0, e⟩
    rw [(equivalent_golaySum_properties e).2.1.defect_zero] at hh
    omega

/-- Among the extremal mixtures for the covering radius only the pure
Golay sums can have a shadow attaining the same bound. -/
theorem reduced_shadow_extremal_iff (h : SelfOrthogonal C)
    (red : ∀ c, C c → weight c ≠ 2) {x : Word n} (hx : Shadow C x)
    (least : ∀ y, Shadow C y → weight x ≤ weight y) :
    22 * weight x + 3 * defect C = 7 * n ↔ ∃ k, Equivalent C (GolaySum k) := by
  constructor
  · intro heq
    obtain ⟨k, b, e, _⟩ := h.covering_eq red (hx.minimum_iff.mp least) heq
    obtain ⟨hn, _, _, hd, _, _, z, hz, hw⟩ := equivalent_golayRepSum_properties e.equivalent
    have := least z hz
    have h0 : b = 0 := by omega
    subst b
    exact ⟨k, e.equivalent⟩
  · rintro ⟨k, e⟩
    obtain ⟨hn, sd, _, hlong, z, hz, hw, _⟩ := equivalent_golaySum_properties e
    have := hlong x hx
    have := least z hz
    rw [sd.defect_zero]
    omega

/-- Reduction-aware inequality, written additively to avoid truncated subtraction. -/
theorem shadow_bound (h : SelfOrthogonal C) {x : Word n} (hx : Shadow C x)
    (least : ∀ y, Shadow C y → weight x ≤ weight y) :
    4 * reducedLength C + 3 * defect C + 22 * weight x ≤ 11 * n := by
  have hl := (h.reduced_shadow hx).minimum_iff.mp (h.reduced_shadow_min hx least)
  have he := h.reduced.coset_bound h.reduced_no_pairs hl
  rw [h.reduced_defect] at he
  have := h.reduced_shadow_weight hx
  omega

/-- The reduced code attains the sharp shadow bound precisely when it is
a sum of shorter Golay codes up to a coordinate permutation. -/
theorem shadow_eq (h : SelfOrthogonal C) {x : Word n} (hx : Shadow C x)
    (least : ∀ y, Shadow C y → weight x ≤ weight y) :
    4 * reducedLength C + 3 * defect C + 22 * weight x = 11 * n ↔
      ∃ k, Equivalent (reducedCode C) (GolaySum k) := by
  rw [← h.reduced.reduced_shadow_extremal_iff h.reduced_no_pairs
    (h.reduced_shadow hx) (h.reduced_shadow_min hx least), h.reduced_defect]
  have := h.reduced_shadow_weight hx
  omega

theorem shadow_eq_selfDual (h : SelfOrthogonal C) {x : Word n} (hx : Shadow C x)
    (least : ∀ y, Shadow C y → weight x ≤ weight y)
    (heq : 4 * reducedLength C + 3 * defect C + 22 * weight x = 11 * n) : SelfDual C := by
  obtain ⟨_, e⟩ := (h.shadow_eq hx least).mp heq
  apply h.selfDual_of_defect_zero
  rw [← h.reduced_defect]
  exact (equivalent_golaySum_properties e).2.1.defect_zero

/-- The long-shadow length bound, including the defect term. -/
theorem sharp_length (h : SelfOrthogonal C) {k : Nat}
    (long : ∀ x, Shadow C x → n ≤ 2 * weight x + 8 * k) :
    4 * reducedLength C + 3 * defect C ≤ 88 * k := by
  obtain ⟨x, hx, least⟩ := h.minimum
  have := h.shadow_bound hx least
  have := long x hx
  omega

theorem sharp_length_eq (h : SelfOrthogonal C) {k : Nat}
    (long : ∀ x, Shadow C x → n ≤ 2 * weight x + 8 * k) :
    4 * reducedLength C + 3 * defect C = 88 * k ↔
      Equivalent (reducedCode C) (GolaySum k) := by
  constructor
  · intro heq
    obtain ⟨x, hx, least⟩ := h.minimum
    have := h.shadow_bound hx least
    have := long x hx
    have he : 4 * reducedLength C + 3 * defect C + 22 * weight x = 11 * n := by omega
    obtain ⟨j, equiv⟩ := (h.shadow_eq hx least).mp he
    have hd := (h.shadow_eq_selfDual hx least he).defect_zero
    have := equivalent_length equiv
    have hj : j = k := by omega
    rwa [hj] at equiv
  · intro equiv
    have hn := equivalent_length equiv
    have hd := (equivalent_golaySum_properties equiv).2.1.defect_zero
    rw [h.reduced_defect] at hd
    omega

theorem sharp_length_iff (h : SelfOrthogonal C) {k : Nat} :
    (4 * reducedLength C + 3 * defect C = 88 * k ∧
      ∀ x, Shadow C x → n ≤ 2 * weight x + 8 * k) ↔
      Equivalent (reducedCode C) (GolaySum k) := by
  constructor
  · exact fun ⟨he, hl⟩ => (h.sharp_length_eq hl).mp he
  · intro equiv
    have hl := h.reduced_shadow_iff.mpr (equivalent_golaySum_properties equiv).2.2.2.1
    exact ⟨(h.sharp_length_eq hl).mpr equiv, hl⟩

end SelfOrthogonal
end
end FJ.BinaryShadows
