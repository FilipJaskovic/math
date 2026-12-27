import FJ.Combinatorics.PartialHadamards.PairedCode

/-!
# Four letters and two real rows

A letter is determined by the residue of its first projection. Indeed its second
projection is the multiplicative inverse of the first, so both real coordinates
can be recovered using the units `2` and `r`.
-/

namespace FJ.Combinatorics.PartialHadamards.Paired

open FJ.Lattices.LongShadows

variable {m r ν : Nat} {a b c d : Int} {U : ModCode m ν}

theorem Letter.norm (hab : Letter a b) : a.natAbs + b.natAbs = 1 := by
  unfold Letter at hab
  omega

theorem Letter.signs (hab : Letter a b) :
    (a + b = 1 ∨ a + b = -1) ∧ (a - b = 1 ∨ a - b = -1) := by
  unfold Letter at hab
  omega

theorem letter_of_signs (hx : a + b = 1 ∨ a + b = -1) (hy : a - b = 1 ∨ a - b = -1) :
    Letter a b := by
  unfold Letter
  omega

theorem Letter.turn (hab : Letter a b) : Letter (-b) a := by
  unfold Letter at *
  omega

theorem Letter.v_odd (hab : Letter a b) (ho : r % 2 = 1) :
    (a - (r : Int) * b) % 2 = 1 := by
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp <;> omega

/-- The comparison value `u/r` for the four letters takes the values
`-r, 1, r, -1`, respectively. -/
theorem Letter.scaled (hab : Letter a b) (r : Nat) :
    b - r * a = -(r : Int) ∨ b - r * a = 1 ∨ b - r * a = r ∨ b - r * a = -1 := by
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

private theorem inverse_unique {m : Nat} {x y u v : Int}
    (hu : (m : Int) ∣ x * u - 1) (hv : (m : Int) ∣ y * v - 1)
    (he : (m : Int) ∣ x - y) : (m : Int) ∣ u - v := by
  obtain ⟨s, hs⟩ := hu
  obtain ⟨t, ht⟩ := hv
  obtain ⟨k, hk⟩ := he
  exact ⟨v * s - u * t - u * v * k, by grind⟩

namespace Root

variable (h : Root m r)
include h

theorem letter_inverse (hab : Letter a b) :
    (m : Int) ∣ (a + (r : Int) * b) * (a - (r : Int) * b) - 1 := by
  obtain ⟨k, hk⟩ := h.sq
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨0, by grind⟩
  · exact ⟨-k, by grind⟩
  · exact ⟨0, by grind⟩
  · exact ⟨-k, by grind⟩

theorem letter_eq (hm : 3 ≤ m) (hab : Letter a b) (hcd : Letter c d)
    (he : (m : Int) ∣ a + (r : Int) * b - (c + r * d)) : a = c ∧ b = d := by
  have he' := inverse_unique (h.letter_inverse hab) (h.letter_inverse hcd) he
  have ha := Int.dvd_add he he'
  have hb := Int.dvd_sub he he'
  rw [show a + (r : Int) * b - (c + r * d) + (a - r * b - (c - r * d)) =
    2 * (a - c) by omega] at ha
  rw [show a + (r : Int) * b - (c + r * d) - (a - r * b - (c - r * d)) =
    2 * (r * (b - d)) by grind] at hb
  have := hab.norm
  have := hcd.norm
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (h.cancel_two ha) (by omega)
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (h.cancel_r (h.cancel_two hb)) (by omega)
  omega

theorem scaled_u (z : IntVec ν × IntVec ν) (i : Fin ν) :
    (m : Int) ∣ -(r : Int) * u r z i - (z.2 i - r * z.1 i) := by
  obtain ⟨k, hk⟩ := h.sq
  unfold u addInt smulInt
  exact ⟨-k * z.2 i, by grind⟩

/-- A scalar cancellable modulo `m` can be canceled in every submodule,
by testing against the orthogonal complement. -/
theorem smul_iff (C : ModCode m ν) {k : Int}
    (hc : ∀ {a : Int}, (m : Int) ∣ k * a → (m : Int) ∣ a) {x : IntVec ν} :
    smulInt k x ∈ C ↔ x ∈ C := by
  refine ⟨fun hx => ?_, C.smul_mem k⟩
  rw [← C.perp_perp h.pos]
  intro y hy
  apply hc
  rw [← dotI_smul_left]
  exact C.le_perp_perp hx hy

theorem readU_realRow (z : IntVec ν × IntVec ν) (i : Fin ν) :
    (m : Int) ∣ readU r (realRow z) i - (1 - (r : Int)) * u r z i := by
  obtain ⟨k, hk⟩ := h.sq
  rw [readU, realRow, left_join, right_join]
  simp only [u, subInt, addInt, smulInt]
  exact ⟨k * z.2 i, by grind⟩

theorem readV_realRow (z : IntVec ν × IntVec ν) (i : Fin ν) :
    (m : Int) ∣ readV r (realRow z) i - (1 + (r : Int)) * v r z i := by
  obtain ⟨k, hk⟩ := h.sq
  rw [readV, realRow, left_join, right_join]
  simp only [v, subInt, addInt, smulInt]
  exact ⟨k * z.2 i, by grind⟩

theorem realRow_mem {z : IntVec ν × IntVec ν} :
    realRow z ∈ E r U ↔ u r z ∈ U ∧ v r z ∈ U.perp := by
  rw [mem_E, U.mem_iff_of_dvd_sub (y := smulInt (1 - (r : Int)) (u r z)) (h.readU_realRow z),
    U.perp.mem_iff_of_dvd_sub (y := smulInt (1 + (r : Int)) (v r z)) (h.readV_realRow z),
    h.smul_iff U h.cancel_minus, h.smul_iff U.perp h.cancel_plus]

theorem u_turn (z : IntVec ν × IntVec ν) (i : Fin ν) :
    (m : Int) ∣ u r (turn z) i - (r : Int) * u r z i := by
  obtain ⟨k, hk⟩ := h.sq
  simp only [turn, u, negInt, addInt, smulInt]
  exact ⟨-k * z.2 i, by grind⟩

theorem v_turn (z : IntVec ν × IntVec ν) (i : Fin ν) :
    (m : Int) ∣ v r (turn z) i - (-(r : Int)) * v r z i := by
  obtain ⟨k, hk⟩ := h.sq
  simp only [turn, v, negInt, subInt, smulInt]
  exact ⟨-k * z.2 i, by grind⟩

theorem turn_mem {z : IntVec ν × IntVec ν} :
    realRow (turn z) ∈ E r U ↔ realRow z ∈ E r U := by
  have hc : ∀ {a : Int}, (m : Int) ∣ -(r : Int) * a → (m : Int) ∣ a := by
    intro a ha
    rw [Int.neg_mul, Int.dvd_neg] at ha
    exact h.cancel_r ha
  rw [h.realRow_mem, h.realRow_mem, U.mem_iff_of_dvd_sub (y := smulInt r (u r z)) (h.u_turn z),
    U.perp.mem_iff_of_dvd_sub (y := smulInt (-(r : Int)) (v r z)) (h.v_turn z),
    h.smul_iff U h.cancel_r, h.smul_iff U.perp hc]

end Root
end FJ.Combinatorics.PartialHadamards.Paired
