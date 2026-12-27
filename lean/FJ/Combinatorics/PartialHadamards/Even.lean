import FJ.Combinatorics.PartialHadamards.EvenRows
import FJ.Combinatorics.PartialHadamards.SignsMinimum
import FJ.Lattices.LongShadows.RankAPI

/-!
# The characteristic minimum at arbitrary modulus

Every characteristic differs from an axis characteristic by twice a
lattice vector. Reflecting in the all-ones line when needed makes the
difference divisible by four, preserving the norm and producing a lift
with sum congruent to the modulus modulo twice the modulus.
-/

namespace FJ.Combinatorics.PartialHadamards

open FJ.Lattices.LongShadows

variable {m n r : Nat} {E : ModCode m n} {U : IntLattice r} {w : IntVec n}

namespace ModCode.IsAdmissible

theorem mu_add (hE : E.IsAdmissible) (hn : n = 4*m) (hm : 0 < m) :
    E.muA + 2*m*E.dA = m*m := by
  obtain ⟨⟨x, hx, hnorm⟩, hmin⟩ := E.muA_spec hn hm
  obtain ⟨y, hy, hy'⟩ := E.square_isLiftA hn hm
  have hle : E.muA ≤ m*m := Int.ofNat_le.mp (by rw [← hy']; exact hmin y hy)
  let i : Fin n := ⟨0, by omega⟩
  have hD : E.DA (subInt x (smulInt m (unitInt i))) := by
    refine ⟨E.sub_mem hx.1 (E.multiple_mem _), ?_⟩
    unfold subInt smulInt
    rw [sumFinInt_sub, sumFinInt_mul_left, sum_unit, Int.mul_one]
    exact hx.2
  obtain ⟨k, hk⟩ := hE.normOnD hD
  simp only [dotI_sub_left, dotI_sub_right, dotI_smul_left, dotI_smul_right] at hk
  simp only [dotI_unit_left, dotI_unit_right, hnorm, unitInt, ↓reduceIte] at hk
  have hd : 2*m ∣ m*m - E.muA := by
    apply Int.natCast_dvd_natCast.mp
    rw [Int.natCast_sub hle, Int.natCast_mul, Int.natCast_mul]
    exact ⟨(m : Int) - x i - k, by grind⟩
  rw [dA, Nat.mul_div_cancel' hd]
  omega

private theorem scaled_parity {a b : Int} (hn : 0 < n) :
    (2*n : Int) ∣ (n : Int)*a - (n : Int)*b ↔ a%2 = b%2 := by
  constructor
  · rintro ⟨k, hk⟩
    have h : a-b = 2*k := by
      apply Int.eq_of_mul_eq_mul_left (show (n : Int) ≠ 0 by omega)
      rw [Int.mul_sub, hk]
      grind
    omega
  · intro h
    obtain ⟨k, hk⟩ := Int.dvd_iff_emod_eq_zero.mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h)
    exact ⟨k, by rw [← Int.mul_sub, hk]; grind⟩

theorem LA_dual (hE : E.IsAdmissible) (hn : n = 4*m) (hm : 0 < m)
    {q : Int} (hq : q ≠ 0) {x : IntVec n}
    (hp : ∀ y, E.LA y → (q*n : Int) ∣ dotI x y) :
    ∃ z, E.LA z ∧ x = smulInt q z := by
  let z : IntVec n := fun i => x i / q
  have he : x = smulInt q z := by
    funext i
    apply Eq.symm
    apply Int.mul_ediv_cancel'
    obtain ⟨k, hk⟩ := hp _ (E.multiple_mem_LA hn (unitInt i))
    rw [dotI_smul_right, dotI_unit_right] at hk
    refine ⟨k, ?_⟩
    apply Int.eq_of_mul_eq_mul_left (show (n : Int) ≠ 0 by omega)
    rw [hk]
    grind
  refine ⟨z, hE.mem_LA_of_pairings hn hm ?_, he⟩
  intro y hy
  obtain ⟨k, hk⟩ := hp y hy
  rw [he, dotI_smul_left, Int.mul_assoc] at hk
  exact ⟨k, Int.eq_of_mul_eq_mul_left hq hk⟩

theorem axis_scaledChar (hE : E.IsAdmissible) (hn : n = 4*m) (hm : 0 < m)
    (i : Fin n) : ScaledChar E.LA (smulInt (n : Int) (unitInt i)) := by
  refine ⟨E.multiple_mem_LA hn _, fun y hy => ?_⟩
  obtain ⟨t, ht⟩ := hE.LA_integral hn hy hy
  rw [dotI_smul_left, dotI_unit_left, ht, scaled_parity (by omega)]
  exact (hE.norm_parity hn hm hy ht i).symm

/-- The `n eᵢ` characteristic and an arbitrary characteristic differ by
twice a lattice vector. In particular all entries agree modulo four. -/
theorem char_coset (hE : E.IsAdmissible) (hn : n = 4*m) (hm : 0 < m)
    (hw : ScaledChar E.LA w) (i : Fin n) :
    ∃ z, E.LA z ∧ subInt w (smulInt (n : Int) (unitInt i)) = smulInt 2 z := by
  apply hE.LA_dual hn hm (by decide)
  intro x hx
  have h := Int.dvd_sub (hw.2 x hx) ((hE.axis_scaledChar hn hm i).2 x hx)
  rw [dotI_sub_left]
  have hs (a b c : Int) : a - b - (c - b) = a - c := by omega
  rwa [hs] at h

theorem oddLift_scaledChar (hE : E.IsAdmissible) (hn : n = 4*m) (hm : 0 < m)
    {a : IntVec n} (ha : E.IsLiftA a) : ScaledChar E.LA (smulInt 4 a) := by
  obtain ⟨k, hk⟩ := ha.2
  have hD : E.DA (smulInt 2 a) := by
    refine ⟨E.smul_mem 2 ha.1, 2*k+1, ?_⟩
    unfold smulInt
    rw [sumFinInt_mul_left]
    grind
  refine ⟨by
    rw [show smulInt 4 a = smulInt 2 (smulInt 2 a) by funext i; simp only [smulInt]; omega]
    exact twice_mem_LA hD, ?_⟩
  intro y hy
  obtain ⟨t, ht⟩ := hE.LA_integral hn hy hy
  have hp := hE.norm_parity hn hm hy ht ⟨0, by omega⟩
  obtain ⟨c, b, hb, rfl⟩ := hy
  obtain ⟨l, hl⟩ := hE.code.orth ha.1 hb.1
  have hd : dotI (smulInt 4 a) (addInt (smulInt c (ones n)) (smulInt 2 b)) =
      n*(c+2*(c*k+l)) := by
    rw [dotI_smul_left, dotI_add_right, dotI_smul_right, dotI_smul_right,
      dotI_ones_right, hl, show (n : Int) = 4*m by omega]
    grind
  rw [hd, ht, scaled_parity (by omega)]
  simp only [addInt, smulInt, ones] at hp
  omega

theorem char_oddLift (hE : E.IsAdmissible) (hn : n = 4*m) (hm : 0 < m)
    (hw : ScaledChar E.LA w) :
    ∃ a, E.IsLiftA a ∧ dotI w w = 16 * dotI a a := by
  let i : Fin n := ⟨0, by omega⟩
  obtain ⟨z, ⟨k, b, hb, rfl⟩, hwz⟩ := hE.char_coset hn hm hw i
  obtain ⟨c, hc⟩ := LA_sum hn hw.1
  have h := hw.2 _ E.ones_mem_LA
  rw [dotI_ones_right, dotI_ones_left, sum_ones, hc] at h
  have hco : c%2 = 1 := (scaled_parity (n := n) (a := c) (b := 1) (by omega)).mp
    (by rwa [Int.mul_one])
  let t := if k%2 = 0 then 0 else c
  have ht : 2*((k-t)/2) = k-t := by unfold t; split <;> omega
  let a := addInt (smulInt m (unitInt i)) (addInt (smulInt ((k-t)/2) (ones n)) b)
  have he : (n : Int) = 4*m := by omega
  refine ⟨a, ⟨E.add_mem (E.multiple_mem _) (E.add_mem (E.smul_mem _ hE.code.ones_mem) hb.1),
    ?_⟩, ?_⟩
  · obtain ⟨l, hl⟩ := hb.2
    refine ⟨2*((k-t)/2)+l, ?_⟩
    unfold a addInt smulInt
    rw [sumFinInt_add, sumFinInt_add, sumFinInt_mul_left, sumFinInt_mul_left, sum_unit,
      sum_ones, hl, he]
    grind
  · have hv : subInt w (smulInt (2*t) (ones n)) = smulInt 4 a := by
      funext j
      have hh := congrFun hwz j
      simp only [a, addInt, smulInt, subInt, ones, he] at hh ⊢
      grind
    have hs : dotI (smulInt 4 a) (smulInt 4 a) = dotI w w := by
      rw [← hv]
      simp only [dotI_sub_left, dotI_sub_right, dotI_smul_left, dotI_smul_right]
      simp only [dotI_ones_left, dotI_ones_right, sum_ones, hc]
      unfold t
      split <;> grind
    rw [dotI_smul_left, dotI_smul_right] at hs
    omega

theorem min_identity (hE : E.IsAdmissible) (hn : n = 4*m) (hm : 0 < m) :
    (n : Int)*(n - 8*E.dA) = 16*(E.muA : Int) := by
  have h := congrArg (fun t : Nat => (t : Int)) (hE.mu_add hn hm)
  simp only [Int.natCast_add, Int.natCast_mul] at h
  rw [show (n : Int) = 4*m by omega]
  grind

/-- Least ordinary squared length of a characteristic in the full model. -/
theorem LA_min (hE : E.IsAdmissible) (hn : n = 4*m) (hm : 0 < m) :
    (∃ w, ScaledChar E.LA w ∧ dotI w w = (n : Int)*(n - 8*E.dA)) ∧
      ∀ w, ScaledChar E.LA w → (n : Int)*(n - 8*E.dA) ≤ dotI w w := by
  obtain ⟨⟨a, ha, he⟩, hmin⟩ := E.muA_spec hn hm
  rw [hE.min_identity hn hm]
  constructor
  · refine ⟨_, hE.oddLift_scaledChar hn hm ha, ?_⟩
    rw [dotI_smul_left, dotI_smul_right, he]
    omega
  · intro w hw
    obtain ⟨b, hb, hsq⟩ := hE.char_oddLift hn hm hw
    have := hmin b hb
    omega

end ModCode.IsAdmissible

namespace ScaledModel

theorem charMin_intA (M : ScaledModel E.LA U) (hE : E.IsAdmissible)
    (hn : n = 4*m) (hm : 0 < m) :
    U.charMin = ((n - 8*E.dA : Int) : Rat) :=
  M.charMin_of_min (by omega) (M.unimodularA hE hn hm) (hE.LA_min hn hm)

theorem charMin_addA (M : ScaledModel E.LA U) (hE : E.IsAdmissible)
    (hn : n = 4*m) (hm : 0 < m) :
    U.charMin + 8*(E.dA : Rat) = n := by
  rw [M.charMin_intA hE hn hm, Rat.intCast_sub, Rat.intCast_mul,
    Rat.intCast_natCast, Rat.intCast_natCast]
  change (n : Rat) - 8*(E.dA : Rat) + 8*(E.dA : Rat) = n
  grind

theorem charMin_mulA (M : ScaledModel E.LA U) (hE : E.IsAdmissible)
    (hn : n = 4*m) (hm : 0 < m) :
    (m : Rat) * U.charMin = 4*(E.muA : Rat) := by
  have he := hE.min_identity hn hm
  have h : (m : Int) * (n - 8*E.dA) = 4*(E.muA : Int) := by
    rw [show (n : Int) = 4*m by omega] at he ⊢
    grind
  rw [M.charMin_intA hE hn hm]
  have hq := congrArg (fun z : Int => (z : Rat)) h
  rw [Rat.intCast_mul, Rat.intCast_mul 4] at hq
  exact hq

theorem charMin_eqA (M : ScaledModel E.LA U) (hE : E.IsAdmissible)
    (hn : n = 4*m) (hm : 0 < m) :
    U.charMin = 4*(E.muA : Rat) / m := by
  rw [← M.charMin_mulA hE hn hm, Rat.mul_comm, rat_mul_div_cancel (rat_natCast_ne_zero (by omega))]

end ScaledModel

namespace ModCode.IsAdmissible

theorem lattice_charMin (hE : E.IsAdmissible) (hn : n = 4*m) (hm : 0 < m) :
    (hE.lattice hn hm).charMin = 4*(E.muA : Rat) / m :=
  (hE.model hn hm).charMin_eqA hE hn hm

theorem lattice_charMin_add (hE : E.IsAdmissible) (hn : n = 4*m) (hm : 0 < m) :
    (hE.lattice hn hm).charMin + 8*(E.dA : Rat) = n :=
  (hE.model hn hm).charMin_addA hE hn hm

open IntLattice

theorem row_bounds_of_rank (H : RankBound) (hE : E.IsAdmissible)
    (hn : n = 4*m) (hm : 0 < m) :
    8 * E.dA ≤ E.rA ∧ E.rA ≤ 23 * E.dA := by
  obtain ⟨hl, hu⟩ := H (hE.lattice hn hm)
  have he := hE.lattice_charMin_add hn hm
  rw [hE.lattice_reducedRank hn hm] at hl hu
  constructor
  · apply Rat.natCast_le_natCast.mp
    rw [Rat.natCast_mul]
    change 8 * (E.dA : Rat) ≤ (E.rA : Rat)
    grind
  · apply Rat.natCast_le_natCast.mp
    rw [Rat.natCast_mul]
    change (E.rA : Rat) ≤ 23 * (E.dA : Rat)
    grind

end ModCode.IsAdmissible
end FJ.Combinatorics.PartialHadamards
