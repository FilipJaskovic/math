import FJ.Combinatorics.PartialHadamards.SeparationSingle
import FJ.Combinatorics.PartialHadamards.SeparationSparse
import FJ.Combinatorics.PartialHadamards.SignsKernel

/-!
# The integral half-difference criterion

Each integral half-difference has squared length less than two. Thus
any two columns g agree except possibly in one position. If two
columns differ there, comparison with this pair forces every other
position to be constant over all columns.
-/

namespace FJ.Combinatorics.PartialHadamards.OuterDesign

open FJ.Lattices.LongShadows

variable {p q u N c : Nat} {D : OuterDesign q u N} {δ x : IntVec (N*q)}
  {B : Fin N → ModCode p (q+1)}

namespace Separation

/-- An integral vector with ternary transform has norm less than two. -/
theorem short (D : OuterDesign q u N) (h : OuterParameters p q u N)
    {v : IntVec N} (hv : ∀ j, linCombInt v D.Y j = 0 ∨
      linCombInt v D.Y j = 1 ∨ linCombInt v D.Y j = -1) : dotI v v ≤ 1 := by
  have he : dotI (linCombInt v D.Y) (linCombInt v D.Y) ≤ sumFinInt (ones N) := by
    apply sum_mono
    intro j
    rcases hv j with hj | hj | hj <;> rw [hj] <;> unfold ones <;> decide
  rw [D.norm_comb_Y, sum_ones] at he
  have hq : 1 < q := by have := h.width; have := h.p_ge; omega
  have hu : u < q*u := by simpa using Nat.mul_lt_mul_of_pos_right hq h.u_pos
  have hn : N < q*u*2 := by rw [h.order, Nat.succ_mul]; omega
  apply Classical.byContradiction
  intro hh
  have := Int.mul_le_mul_of_nonneg_left (show 2 ≤ dotI v v by omega)
    (show (0 : Int) ≤ ((q*u : Nat) : Int) by omega)
  omega

theorem single_support {v : IntVec N} (h : dotI v v ≤ 1)
    {i j : Fin N} (hi : v i ≠ 0) (hne : j ≠ i) : v j = 0 := by
  apply Classical.byContradiction
  intro hj
  have he : sumFinInt (fun t => unitInt i t + unitInt j t) ≤ dotI v v := by
    apply sum_mono
    intro t
    by_cases hti : t = i
    · subst t
      simp only [unitInt, if_neg (Ne.symm hne)]
      have := int_sq_pos hi
      omega
    by_cases htj : t = j
    · subst t
      simp only [unitInt, if_neg hne]
      have := int_sq_pos hj
      omega
    simp only [unitInt, if_neg hti, if_neg htj, Int.add_zero]
    exact int_sq_nonneg _
  rw [sumFinInt_add, sum_unit, sum_unit] at he
  omega

end Separation

namespace Lift

open Separation

variable (R : D.Lift δ B x c)

/-- After dividing by c, every finite half-difference is integral. -/
def HalfIntegral : Prop := ∀ z z' i, (c : Int) ∣ R.half z z' i

theorem integral_of_independent {P : Fin N → Prop}
    (hs : ∀ i, ¬ P i → R.f i = zeroInt _) (hi : D.IndependentMod P c) :
    R.HalfIntegral := by
  intro z z'
  apply hi
  · intro i hn
    simp [half, g, hs i hn, zeroInt]
  · intro j
    rw [R.transform_half, smulInt]
    exact Int.dvd_mul_right _ _

theorem agree (h : R.HalfIntegral) (z z' : Fin q) {i j : Fin N}
    (hi : R.g z i ≠ R.g z' i) (hne : j ≠ i) : R.g z j = R.g z' j := by
  let v : IntVec N := fun i => R.half z z' i / (c : Int)
  have he : smulInt c v = R.half z z' := funext fun i => Int.mul_ediv_cancel' (h z z' i)
  have hc : (c : Int) ≠ 0 := by have := R.hc; omega
  have hv : linCombInt v D.Y = R.delta z z' := by
    have hh := R.transform_half z z'
    rw [← he, scale_comb] at hh
    exact funext fun k => Int.eq_of_mul_eq_mul_left hc (congrFun hh k)
  have hn : dotI v v ≤ 1 := short D R.hB.sizes (fun t => by
    rw [hv]
    exact R.delta_ternary z z' t)
  have hdiff : ∀ a, v a = 0 → R.g z a = R.g z' a := by
    intro a ha
    have hh := R.half_eq z z' a
    rw [← he, smulInt, ha, Int.mul_zero] at hh
    omega
  exact hdiff j (single_support hn (fun h => hi (hdiff i h)) hne)

/-- Once two columns differ, the exceptional position is fixed. -/
theorem constant_off_one (h : R.HalfIntegral) :
    ∃ i, ∀ j, j ≠ i → ∀ z z', R.g z j = R.g z' j := by
  by_cases hd : ∃ z z' i, R.g z i ≠ R.g z' i
  · obtain ⟨z, z', i, hi⟩ := hd
    refine ⟨i, fun j hj => ?_⟩
    have hh := R.agree h z z' hi hj
    have ht : ∀ t, R.g t j = R.g z j := by
      intro t
      by_cases he : R.g t i = R.g z i
      · have he' : R.g t i ≠ R.g z' i := fun e => hi (he.symm.trans e)
        exact (R.agree h t z' he' hj).trans hh.symm
      · exact R.agree h t z he hj
    exact fun t t' => (ht t).trans (ht t').symm
  · have hn := R.hB.sizes.n_pos
    exact ⟨⟨0, Nat.pos_of_mul_pos_right hn⟩, fun j _ z z' =>
      Classical.byContradiction fun ht => hd ⟨z,z',j,ht⟩⟩

/-- Lemma 9.1 for integral half-differences. -/
theorem local_of_integral (ht : ∀ i, 2 ≤ (B i).t) (h : R.HalfIntegral) :
    D.Local δ B x := by
  obtain ⟨i, hi⟩ := R.constant_off_one h
  exact R.local_of_single i (fun j hj => R.zero_of_constant j (ht j) (hi j hj))

/-- The nonzero components have scaled norm at least two because the
unit vectors are precisely the already counted local signs. -/
theorem component_bound (i : Fin N) (hi : R.f i ≠ zeroInt _) :
    2 * ((q+1 : Nat) : Int) ≤ dotI (R.f i) (R.f i) := by
  have hp := R.hB.sizes
  have he := R.hB.localCode i
  have hk := R.mem i
  have hl := (ModCode.K_iff.mp hk).1
  obtain ⟨m, hm⟩ := he.L_integral hp.width hp.p_ge hp.p_odd hl hl
  have hn := norm_pos hi
  have hmpos : 0 < m := by
    apply Classical.byContradiction
    intro h
    have := Int.mul_le_mul_of_nonneg_left (show m ≤ 0 by omega)
      (show (0 : Int) ≤ ((q+1 : Nat) : Int) by omega)
    rw [Int.mul_zero] at this
    omega
  have hm1 : m ≠ 1 := by
    intro h
    rw [h, Int.mul_one] at hm
    have hs := (he.K_unit_iff hp.width hp.p_ge hp.p_odd hk).mp hm
    have := R.orth i (R.f i) ⟨hk.1, hs, Or.inl hk.2.1⟩
    omega
  rw [hm, Int.mul_comm 2]
  exact Int.mul_le_mul_of_nonneg_left (by omega) (by omega)

/-- The number of occupied positions is at most c²/2. -/
theorem support_bound (I : List (Fin N)) (hn : I.Nodup)
    (hs : ∀ i ∈ I, R.f i ≠ zeroInt _) : 2 * I.length ≤ c*c := by
  let p := fun i => decide (i ∈ I)
  have hp : I.Perm ((List.finRange N).filter p) := by
    apply (List.perm_ext_iff_of_nodup hn ((List.nodup_finRange N).filter p)).mpr
    simp [p]
  have he : sumFinInt (fun i => (2 * ((q+1 : Nat) : Int)) * (if p i then 1 else 0)) ≤
      sumFinInt (fun i => dotI (R.f i) (R.f i)) := by
    apply sum_mono
    intro i
    by_cases h : i ∈ I
    · simp [p, h]
      exact R.component_bound i (hs i h)
    · simp [p, h]
      exact norm_nonneg _
  rw [sumFinInt_mul_left, indicator_count, ← hp.length_eq, R.energy] at he
  apply Int.ofNat_le.mp
  apply Int.le_of_mul_le_mul_right (a := ((q+1 : Nat) : Int)) _ (by omega)
  simp only [Int.natCast_mul, Int.cast_ofNat_Int]
  grind

theorem local_of_three (R : D.Lift δ B x 3) (ht : ∀ i, 2 ≤ (B i).t) : D.Local δ B x := by
  have h := R.hB.sizes
  have hq : 9 < q := by have := h.width; have := h.p_ge; omega
  apply R.local_of_integral ht
  apply R.integral_of_independent (P := fun i => R.f i ≠ zeroInt _)
    (fun _ hi => Classical.byContradiction hi)
  apply D.independentMod_three hq h.u_pos h.order
  intro I hn hs
  have := R.support_bound I hn hs
  omega

end Lift
end FJ.Combinatorics.PartialHadamards.OuterDesign
