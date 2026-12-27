import FJ.Combinatorics.PartialHadamards.PathsFactors

/-!
# Isotropic generators of a cyclic image at odd modulus

Any two isotropic lifts generating the same cyclic subgroup modulo an
isotropic code are mutually orthogonal modulo m. This is the step that
permits grouping new signs by cyclic subgroups even at composite moduli.
-/

namespace FJ.Combinatorics.PartialHadamards.ModCode

open FJ.Lattices.LongShadows

variable {m n : Nat} {E : ModCode m n} {x y z : IntVec n}

private theorem cancel_two_dvd {a : Int} (hodd : m % 2 = 1)
    (h : (m : Int) ∣ 2 * a) : (m : Int) ∣ a := by
  have hc : Nat.Coprime m 2 := by
    apply Nat.Coprime.symm
    rw [Nat.Coprime, Nat.gcd_rec, hodd, Nat.gcd_one_left]
  rw [Int.ofNat_dvd_left, Int.natAbs_mul] at h
  exact Int.ofNat_dvd_left.mpr (hc.dvd_of_dvd_mul_left h)

theorem orth_of_sub_isotropic (hodd : m % 2 = 1)
    (hx : (m : Int) ∣ dotI x x) (hy : (m : Int) ∣ dotI y y)
    (he : (m : Int) ∣ dotI (subInt x y) (subInt x y)) :
    (m : Int) ∣ dotI x y := by
  apply cancel_two_dvd hodd
  have hh := Int.dvd_sub (Int.dvd_add hx hy) he
  rw [dotI_sub_left, dotI_sub_right, dotI_sub_right, dotI_comm y x] at hh
  rwa [show dotI x x + dotI y y -
    (dotI x x - dotI x y - (dotI x y - dotI y y)) = 2 * dotI x y by omega] at hh

theorem smul_isotropic (hx : (m : Int) ∣ dotI x x) (a : Int) :
    (m : Int) ∣ dotI (smulInt a x) (smulInt a x) := by
  rw [dotI_smul_left, dotI_smul_right]
  exact Int.dvd_mul_of_dvd_right (Int.dvd_mul_of_dvd_right hx)

/-- Orthogonality to E and to the chosen generator gives orthogonality to every lift. -/
theorem orth_of_mem_add_line (hE : E.IsIsotropic) (hz : z ∈ E)
    (hx : (m : Int) ∣ dotI z x) (hy : y ∈ E.add (line m x)) :
    (m : Int) ∣ dotI z y := by
  obtain ⟨a, ha⟩ := mem_add_line.mp hy
  have he := hE.orth hz ha
  rw [dotI_sub_right, dotI_smul_right] at he
  have hs := Int.dvd_add he (Int.dvd_mul_of_dvd_right (b := a) hx)
  rwa [Int.sub_add_cancel] at hs

/-- At odd modulus the cyclic image determines the pairing of its isotropic generators. -/
theorem orth_of_add_line_eq (hodd : m % 2 = 1) (hE : E.IsIsotropic)
    (hx : (m : Int) ∣ dotI x x) (hy : (m : Int) ∣ dotI y y)
    (he : E.add (line m x) = E.add (line m y)) :
    (m : Int) ∣ dotI x y := by
  obtain ⟨hx', hy'⟩ := add_line_eq_iff.mp he
  obtain ⟨a, ha⟩ := mem_add_line.mp hy'
  have hu := orth_of_sub_isotropic hodd hy (smul_isotropic hx a) (hE.orth ha ha)
  have he' : (m : Int) ∣ dotI (subInt y (smulInt a x)) y := by
    rw [dotI_sub_left, dotI_comm (smulInt a x) y]
    exact Int.dvd_sub hy hu
  have hh := orth_of_mem_add_line hE ha he' hx'
  rw [dotI_sub_left, dotI_smul_left, dotI_comm y x] at hh
  have hs := Int.dvd_add hh (Int.dvd_mul_of_dvd_right (b := a) hx)
  rwa [Int.sub_add_cancel] at hs

theorem adjoin_le_of_mem (hE : E.IsIsotropic) (hx : (m : Int) ∣ dotI x x)
    (hy : y ∈ E.adjoin x) (hx' : x ∈ E.add (line m y)) :
    E.adjoin y ≤ E.adjoin x := by
  apply add_le (line_le hy)
  intro z hz
  exact (mem_adjoin_of_mem hx hz.1).mpr
    (orth_of_mem_add_line hE hz.1 (mem_perp_line.mp hz.2) hx')

/-- The extension from an isotropic generator depends exactly on its cyclic image. -/
theorem adjoin_eq_iff (hodd : m % 2 = 1) (hE : E.IsIsotropic)
    (hx : (m : Int) ∣ dotI x x) (hy : (m : Int) ∣ dotI y y) :
    E.adjoin x = E.adjoin y ↔ E.add (line m x) = E.add (line m y) := by
  constructor
  · intro he
    apply add_line_eq_iff.mpr
    exact ⟨((mem_adjoin_iff hy).mp (he ▸ E.mem_adjoin x)).1,
      ((mem_adjoin_iff hx).mp (he.symm ▸ E.mem_adjoin y)).1⟩
  · intro he
    have ho := orth_of_add_line_eq hodd hE hx hy he
    obtain ⟨hx', hy'⟩ := add_line_eq_iff.mp he
    exact le_antisymm (adjoin_le_of_mem hE hy ((mem_adjoin_iff hy).mpr ⟨hx', ho⟩) hy')
      (adjoin_le_of_mem hE hx ((mem_adjoin_iff hx).mpr ⟨hy', dotI_comm x y ▸ ho⟩) hx')

/-- Isotropic vectors in a prime-order image are either old or generators. -/
theorem adjoin_prime_mem_iff (hodd : m % 2 = 1) (hE : E.IsIsotropic)
    (hx : (m : Int) ∣ dotI x x) (hy : (m : Int) ∣ dotI y y)
    (hp : Prime (E.order x)) (hnew : y ∉ E) :
    y ∈ E.adjoin x ↔ E.add (line m y) = E.add (line m x) := by
  have hm : 0 < m := by omega
  constructor
  · intro h
    have hy' := ((mem_adjoin_iff hx).mp h).1
    have hp' : Prime ((E.add (line m x)).index E) := by rwa [index_add_line _ hm]
    exact add_line_eq_of_order hm (E.le_add_left _) hy' (order_of_prime_index hm hp' hy' hnew)
  · intro h
    rw [← (adjoin_eq_iff hodd hE hy hx).mpr h]
    exact E.mem_adjoin y

end FJ.Combinatorics.PartialHadamards.ModCode
