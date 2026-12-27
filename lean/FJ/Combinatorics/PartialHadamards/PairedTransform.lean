import FJ.Combinatorics.PartialHadamards.PairedBasic
import FJ.Combinatorics.PartialHadamards.Code

/-!
# The change of coordinates

Multiplication by two, by the square root and by one plus or minus that root
can be canceled modulo `m`. The two integral projections therefore give an
invertible change of variables, even at composite moduli.
-/

namespace FJ.Combinatorics.PartialHadamards.Paired

open FJ.Lattices.LongShadows

variable {m r ν : Nat}

def invTwo (m : Nat) : Int := (m : Int) / 2 + 1

/-- Inverse to the pair of projections, on residues. -/
def restore (m r : Nat) (s t : IntVec ν) : IntVec (ν + ν) :=
  join (smulInt (invTwo m) (addInt s t))
    (smulInt ((r : Int) * invTwo m) (subInt s t))

namespace Root

variable (h : Root m r)
include h

theorem invTwo_eq : 2 * invTwo m = (m : Int) + 1 := by
  have := h.odd
  unfold invTwo
  omega

theorem cancel_two {a : Int} (ha : (m : Int) ∣ 2 * a) : (m : Int) ∣ a := by
  have hs := Int.dvd_sub (Int.dvd_mul_of_dvd_right (b := invTwo m) ha)
    (Int.dvd_mul_right (m : Int) a)
  have := h.invTwo_eq
  rwa [show invTwo m * (2 * a) - (m : Int) * a = a by grind] at hs

theorem cancel_r {a : Int} (ha : (m : Int) ∣ (r : Int) * a) : (m : Int) ∣ a := by
  have hs := Int.dvd_sub (Int.dvd_mul_of_dvd_left (c := a) h.sq)
    (Int.dvd_mul_of_dvd_right (b := (r : Int)) ha)
  rwa [show ((r : Int) * r + 1) * a - r * (r * a) = a by grind] at hs

theorem cancel_plus {a : Int} (ha : (m : Int) ∣ (1 + (r : Int)) * a) : (m : Int) ∣ a := by
  apply h.cancel_two
  have hs := Int.dvd_add (Int.dvd_mul_of_dvd_left (c := a) h.sq)
    (Int.dvd_mul_of_dvd_right (b := 1 - (r : Int)) ha)
  rwa [show ((r : Int) * r + 1) * a + (1 - r) * ((1 + r) * a) = 2 * a by grind] at hs

theorem cancel_minus {a : Int} (ha : (m : Int) ∣ (1 - (r : Int)) * a) : (m : Int) ∣ a := by
  apply h.cancel_two
  have hs := Int.dvd_add (Int.dvd_mul_of_dvd_left (c := a) h.sq)
    (Int.dvd_mul_of_dvd_right (b := 1 + (r : Int)) ha)
  rwa [show ((r : Int) * r + 1) * a + (1 + r) * ((1 - r) * a) = 2 * a by grind] at hs

theorem readU_restore (s t : IntVec ν) (i : Fin ν) :
    (m : Int) ∣ readU r (restore m r s t) i - s i := by
  rw [readU, restore, left_join, right_join]
  simp only [subInt, smulInt, addInt]
  have hs := Int.dvd_sub (Int.dvd_mul_right (m : Int) (s i))
    (Int.dvd_mul_of_dvd_left (c := invTwo m * (s i - t i)) h.sq)
  have := h.invTwo_eq
  rwa [show (m : Int) * s i - ((r : Int) * r + 1) * (invTwo m * (s i - t i)) =
    invTwo m * (s i + t i) - r * (r * invTwo m * (s i - t i)) - s i by grind] at hs

theorem readV_restore (s t : IntVec ν) (i : Fin ν) :
    (m : Int) ∣ readV r (restore m r s t) i - t i := by
  rw [readV, restore, left_join, right_join]
  simp only [subInt, smulInt, addInt]
  have hs := Int.dvd_add (Int.dvd_mul_right (m : Int) (t i))
    (Int.dvd_mul_of_dvd_left (c := invTwo m * (s i - t i)) h.sq)
  have := h.invTwo_eq
  rwa [show (m : Int) * t i + ((r : Int) * r + 1) * (invTwo m * (s i - t i)) =
    invTwo m * (s i + t i) + r * (r * invTwo m * (s i - t i)) - t i by grind] at hs

/-- Agreement in both new coordinates implies agreement in the original coordinates. -/
theorem read_inj {p q : IntVec (ν + ν)}
    (hu : ∀ i, (m : Int) ∣ readU r p i - readU r q i)
    (hv : ∀ i, (m : Int) ∣ readV r p i - readV r q i) :
    ∀ i, (m : Int) ∣ p i - q i := by
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · apply h.cancel_two
    have hh := Int.dvd_add (hu j) (hv j)
    simp only [readU, readV, left, right, addInt, subInt, smulInt] at hh
    rwa [show 2 * (p (j.castAdd ν) - q (j.castAdd ν)) =
      (p (j.castAdd ν) - r * p (Fin.natAdd ν j) - (q (j.castAdd ν) - r * q (Fin.natAdd ν j))) +
      (p (j.castAdd ν) + r * p (Fin.natAdd ν j) - (q (j.castAdd ν) + r * q (Fin.natAdd ν j))) by omega]
  · apply h.cancel_two
    apply h.cancel_r
    have hh := Int.dvd_sub (hv j) (hu j)
    simp only [readU, readV, left, right, addInt, subInt, smulInt] at hh
    rwa [show (r : Int) * (2 * (p (Fin.natAdd ν j) - q (Fin.natAdd ν j))) =
      (p (j.castAdd ν) + r * p (Fin.natAdd ν j) - (q (j.castAdd ν) + r * q (Fin.natAdd ν j))) -
      (p (j.castAdd ν) - r * p (Fin.natAdd ν j) - (q (j.castAdd ν) - r * q (Fin.natAdd ν j))) by grind]

theorem restore_read (p : IntVec (ν + ν)) (i : Fin (ν + ν)) :
    (m : Int) ∣ restore m r (readU r p) (readV r p) i - p i :=
  h.read_inj (h.readU_restore _ _) (h.readV_restore _ _) i

theorem restore_mem {s t : IntVec ν} {U : ModCode m ν} :
    restore m r s t ∈ E r U ↔ s ∈ U ∧ t ∈ U.perp := by
  rw [mem_E, U.mem_iff_of_dvd_sub (h.readU_restore s t),
    U.perp.mem_iff_of_dvd_sub (h.readV_restore s t)]

/-- The projections convert twice the dot product into the cross-pairing. -/
theorem pairing (p q : IntVec (ν + ν)) :
    (m : Int) ∣ dotI (readU r p) (readV r q) + dotI (readV r p) (readU r q) - 2 * dotI p q := by
  rw [dot_split p q]
  simp only [readU, readV, dotI_sub_left, dotI_add_left, dotI_add_right, dotI_sub_right,
    dotI_smul_left, dotI_smul_right]
  obtain ⟨k, hk⟩ := h.sq
  exact ⟨-2 * k * dotI (right p) (right q), by grind⟩

/-- In the paper's coordinates the pairing has no factor of two. -/
theorem pairing_real (z t : IntVec ν × IntVec ν) :
    (m : Int) ∣ dotI (realRow z) (realRow t) -
      (dotI (u r z) (v r t) + dotI (v r z) (u r t)) := by
  rw [realRow, realRow, dot_join]
  simp only [u, v, dotI_sub_left, dotI_add_left, dotI_add_right, dotI_sub_right,
    dotI_smul_left, dotI_smul_right]
  obtain ⟨k, hk⟩ := h.sq
  exact ⟨2 * k * dotI z.2 t.2, by grind⟩

end Root
end FJ.Combinatorics.PartialHadamards.Paired
