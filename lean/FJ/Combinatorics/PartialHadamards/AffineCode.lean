import FJ.Combinatorics.PartialHadamards.AffineSums
import FJ.Combinatorics.PartialHadamards.PairedTransform

/-!
# The half-code of the present classes

A single class gives the functions constant on its fibers with vanishing
total. Its perpendicular is cut out by equality of the line sums and
vanishing of the total. These descriptions use integer congruences, so
they also apply over composite moduli.
-/

namespace FJ.Combinatorics.PartialHadamards.Affine

open FJ.Lattices.LongShadows

variable {m r ν : Nat} {e : Parallel r ν} {S : List (Parallel r ν)}
variable {x : IntVec ν} {U : ModCode m ν}

theorem mem_of_smul_inv {a b : Int} (hab : (m : Int) ∣ a * b - 1) (hx : smulInt a x ∈ U) :
    x ∈ U := by
  apply (U.mem_iff_of_dvd_sub (y := smulInt b (smulInt a x)) ?_).mpr (U.smul_mem b hx)
  intro i
  have hd := Int.dvd_mul_of_dvd_left (c := -x i) hab
  unfold smulInt
  rwa [show x i - b * (a * x i) = (a*b-1)*(-x i) by grind]

theorem Parallel.ell_inf (e : Parallel r ν) (t : Fin r) (i : Fin ν) (hi : i.val = 0) :
    e.ell t i = 0 := by simp [ell, addInt, smulInt, inc, plane, hi]

theorem Parallel.ell_finite (e : Parallel r ν) (t : Fin r) {i : Fin ν} (hi : i.val ≠ 0) :
    e.ell t i = (if e.idx i = t then 1 else 0) + (r : Int) := by
  simp [ell, addInt, smulInt, inc, plane, hi]

theorem Parallel.combination (e : Parallel r ν) (b : IntVec r) {i : Fin ν} (hi : i.val ≠ 0) :
    linCombInt b e.ell i = b (e.idx i) + (r : Int) * sumFinInt b := by
  unfold linCombInt
  rw [sumFinInt_congr (g := fun t => (if t = e.idx i then b t else 0) + r * b t) (fun t => by
    rw [e.ell_finite t hi]; by_cases h : t = e.idx i
    · simp [h]; grind
    · simp [h, Ne.symm h]; grind)]
  rw [sumFinInt_add, sumFinInt_single, sumFinInt_mul_left]

theorem Parallel.combination_inf (e : Parallel r ν) (b : IntVec r) {i : Fin ν} (hi : i.val = 0) :
    linCombInt b e.ell i = 0 := by
  apply sumFinInt_zero
  intro t; rw [e.ell_inf t i hi, Int.mul_zero]

/-- Every generator and therefore its entire span is constant modulo `m` on a fiber. -/
theorem single_const (hx : x ∈ full m [e]) {i j : Fin ν}
    (hi : i.val ≠ 0) (hj : j.val ≠ 0) (he : e.idx i = e.idx j) :
    (m : Int) ∣ x i - x j := by
  have h : subInt (unitInt i) (unitInt j) ∈ (full m [e]).perp := by
    apply ModCode.mem_perp_span.mpr
    rintro y (rfl | ⟨f, hf, t, rfl⟩)
    · rw [dotI_sub_left, dotI_unit_left, dotI_unit_left]
      exact Int.dvd_zero _
    · have hfe := List.mem_singleton.mp hf
      rw [hfe, dotI_sub_left, dotI_unit_left, dotI_unit_left,
        e.ell_finite t hi, e.ell_finite t hj, he, Int.sub_self]
      exact Int.dvd_zero _
  have := h hx
  rwa [dotI_sub_left, dotI_unit_left, dotI_unit_left] at this

namespace Params

variable (A : Params m r ν)
include A

theorem mem_of_smul_r (hx : smulInt r x ∈ U) : x ∈ U := by
  apply mem_of_smul_inv (b := -(r : Int)) _ hx
  rw [show (r : Int) * -r - 1 = -((r : Int)*r+1) by grind]
  exact Int.dvd_neg.mpr A.root.sq

theorem mem_of_smul_two_r (hx : smulInt (2 * (r : Int)) x ∈ U) : x ∈ U := by
  apply A.mem_of_smul_r
  apply mem_of_smul_inv (a := 2) (b := Paired.invTwo m)
  · rw [A.root.invTwo_eq, Int.add_sub_cancel]; exact Int.dvd_refl _
  · rwa [show smulInt 2 (smulInt r x) = smulInt (2 * (r : Int)) x by
      funext i; simp [smulInt, Int.mul_assoc]]

theorem ones_perp_full (S : List (Parallel r ν)) : ones ν ∈ (full m S).perp := by
  apply ModCode.mem_perp_span.mpr
  intro y hy
  rw [dotI_ones_left]
  rcases hy with rfl | ⟨f, _, t, rfl⟩
  · rw [sum_ones, A.hν, Int.natCast_mul]
    exact Int.dvd_mul_left _ _
  · rw [f.sum_ell A, Int.add_comm 1]
    exact Int.dvd_mul_of_dvd_right A.root.sq

theorem sum_full (hx : x ∈ full m S) : (m : Int) ∣ sumFinInt x := by
  rw [← dotI_ones_left]
  exact A.ones_perp_full S hx

/-- Decomposition by the line sums avoids any choices of fiber representatives. -/
theorem single_mem_iff (e : Parallel r ν) {x : IntVec ν} :
    x ∈ full m [e] ↔ (m : Int) ∣ sumFinInt x ∧
      ∀ i j, i.val ≠ 0 → j.val ≠ 0 → e.idx i = e.idx j → (m : Int) ∣ x i - x j := by
  constructor
  · exact fun hx => ⟨A.sum_full hx, fun _ _ hi hj he => single_const hx hi hj he⟩
  rintro ⟨hs, hc⟩
  let b : IntVec r := fun t => e.lineSum t x
  let y := addInt (smulInt ((r : Int) * x A.inf) (ones ν)) (linCombInt b e.ell)
  have hy : y ∈ full m [e] :=
    (full m [e]).add_mem ((full m [e]).smul_mem _ (ones_mem_full _ _))
      ((full m [e]).linComb_mem b e.ell (fun t => ell_mem_full List.mem_cons_self m t))
  apply A.mem_of_smul_r
  apply ((full m [e]).mem_iff_of_dvd_sub (y := y) ?_).mpr hy
  intro i
  simp only [y, addInt, smulInt, ones, Int.mul_one]
  by_cases hi : i.val = 0
  · rw [e.combination_inf b hi, (A.inf_iff i).mpr hi, Int.add_zero, Int.sub_self]
    exact Int.dvd_zero _
  have hb : sumFinInt b = sumFinInt x - x A.inf := (e.sum_lines x).trans (A.dot_plane x)
  rw [e.combination b hi, hb]
  have hline : (m : Int) ∣ (r : Int) * x i - b (e.idx i) := by
    have hl := sum_dvd (e.points (e.idx i)) (fun j => x i - x j) (d := m) (fun j hj => by
      obtain ⟨hj₀, hji⟩ := e.mem_points.mp hj
      exact hc i j hi hj₀ hji.symm)
    rw [sumListInt_map_sub, sum_const, e.points_length] at hl
    exact hl
  have h := Int.dvd_sub hline (Int.dvd_mul_of_dvd_right (b := (r : Int)) hs)
  rwa [show (r : Int) * x i - (r * x A.inf + (b (e.idx i) + r * (sumFinInt x - x A.inf))) =
    r * x i - b (e.idx i) - r * sumFinInt x by grind]

theorem dot_ell (e : Parallel r ν) (t : Fin r) (x : IntVec ν) :
    dotI x (e.ell t) = e.lineSum t x + r * (sumFinInt x - x A.inf) := by
  rw [Parallel.ell, dotI_add_right, dotI_smul_right, ← e.lineSum_dot, A.dot_plane]

theorem full_perp_iff (S : List (Parallel r ν)) {x : IntVec ν} :
    x ∈ (full m S).perp ↔ (m : Int) ∣ sumFinInt x ∧
      ∀ e ∈ S, ∀ t, (m : Int) ∣ e.lineSum t x - r * x A.inf := by
  constructor
  · intro hx
    have hs := hx (ones_mem_full _ _)
    rw [dotI_ones_right] at hs
    refine ⟨hs, ?_⟩
    intro e he t
    have h := hx (ell_mem_full he m t)
    rw [A.dot_ell] at h
    have h' := Int.dvd_sub h (Int.dvd_mul_of_dvd_right (b := (r : Int)) hs)
    rwa [show e.lineSum t x + r * (sumFinInt x - x A.inf) - r * sumFinInt x =
      e.lineSum t x - r * x A.inf by grind] at h'
  · rintro ⟨hs, he⟩
    apply ModCode.mem_perp_span.mpr
    rintro y (rfl | ⟨e, he', t, rfl⟩)
    · rwa [dotI_ones_right]
    · rw [A.dot_ell]
      have h := Int.dvd_add (he e he' t) (Int.dvd_mul_of_dvd_right (b := (r : Int)) hs)
      rwa [show e.lineSum t x + r * (sumFinInt x - x A.inf) =
        e.lineSum t x - r * x A.inf + r * sumFinInt x by grind]

theorem single_perp_iff (e : Parallel r ν) {x : IntVec ν} :
    x ∈ (full m [e]).perp ↔ (m : Int) ∣ sumFinInt x ∧
      ∀ t u, (m : Int) ∣ e.lineSum t x - e.lineSum u x := by
  rw [A.full_perp_iff]
  constructor
  · rintro ⟨hs, hf⟩
    refine ⟨hs, fun t u => ?_⟩
    have h := Int.dvd_sub (hf e List.mem_cons_self t) (hf e List.mem_cons_self u)
    rwa [show e.lineSum t x - r * x A.inf - (e.lineSum u x - r * x A.inf) =
      e.lineSum t x - e.lineSum u x by omega] at h
  · rintro ⟨hs, hf⟩
    refine ⟨hs, ?_⟩
    intro f h t
    have he := List.mem_singleton.mp h
    subst f
    have hh := sum_dvd (List.finRange r) (fun u => e.lineSum t x - e.lineSum u x)
      (d := m) (fun u _ => hf t u)
    rw [sumListInt_map_sub, sum_const, List.length_finRange] at hh
    change (m : Int) ∣ (r : Int) * e.lineSum t x - sumFinInt (fun u => e.lineSum u x) at hh
    rw [e.sum_lines, A.dot_plane] at hh
    apply A.root.cancel_r
    have hd := Int.dvd_sub (Int.dvd_add hh hs) (Int.dvd_mul_of_dvd_left (c := x A.inf) A.root.sq)
    rwa [show (r : Int) * (e.lineSum t x - r * x A.inf) =
      r * e.lineSum t x - (sumFinInt x - x A.inf) + sumFinInt x - (r*r+1) * x A.inf by grind]

end Params
end FJ.Combinatorics.PartialHadamards.Affine
