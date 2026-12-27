import FJ.Combinatorics.PartialHadamards.SeparationBasic
import FJ.Lattices.LongShadows.ModularOmega

/-!
# Denominators of half-differences

The Gram identity permits cancellation at every factor coprime to the
outer row weight. For the other factors use row independence modulo
one prime at a time. This treats repeated primes and requires no
coprimality between the local modulus and the outer row weight.
-/

namespace FJ.Combinatorics.PartialHadamards.OuterDesign

open FJ.Lattices.LongShadows

variable {q u N c r s : Nat} {D : OuterDesign q u N} {P Q : Fin N → Prop}

namespace Separation

theorem sum_mono {f g : Fin N → Int} (h : ∀ i, f i ≤ g i) : sumFinInt f ≤ sumFinInt g := by
  induction N with
  | zero => exact Int.le_refl 0
  | succ N ih =>
    rw [sumFinInt_succ, sumFinInt_succ]
    exact Int.add_le_add (h 0) (ih fun i => h i.succ)

theorem sum_const (n : Nat) (a : Int) : sumFinInt (fun _ : Fin n => a) = n * a := by
  induction n with
  | zero => simp [sumFinInt]
  | succ n ih =>
    rw [sumFinInt_succ, ih, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
    omega

theorem sum_dvd {a : Int} {f : Fin N → Int} (h : ∀ i, a ∣ f i) : a ∣ sumFinInt f := by
  induction N with
  | zero => exact Int.dvd_zero a
  | succ N ih =>
    rw [sumFinInt_succ]
    exact Int.dvd_add (h 0) (ih fun i => h i.succ)

theorem scale_comb (a : Int) (z : IntVec N) (v : Fin N → IntVec N) :
    linCombInt (smulInt a z) v = smulInt a (linCombInt z v) := by
  funext j
  simp only [linCombInt, smulInt, Int.mul_assoc, sumFinInt_mul_left]

end Separation

open Separation

theorem dot_comb_Y (D : OuterDesign q u N) (z : IntVec N) (i : Fin N) :
    dotI (linCombInt z D.Y) (D.Y i) = ((q*u : Nat) : Int) * z i := by
  rw [dotI_linComb_left]
  refine Eq.trans ?_ (sumFinInt_single i fun j => ((q*u : Nat) : Int) * z j)
  exact sumFinInt_congr fun j => by
    by_cases h : j = i <;> simp [D.YY, h, Int.mul_comm]

theorem norm_comb_Y (D : OuterDesign q u N) (z : IntVec N) :
    dotI (linCombInt z D.Y) (linCombInt z D.Y) = ((q*u : Nat) : Int) * dotI z z := by
  rw [dotI_linComb_right, dotI, ← sumFinInt_mul_left]
  exact sumFinInt_congr fun i => by rw [D.dot_comb_Y, Int.mul_left_comm]

theorem IndependentMod.mono (h : D.IndependentMod P r) (hsub : ∀ i, Q i → P i) :
    D.IndependentMod Q r :=
  fun z hz => h z (fun i hi => hz i (fun hq => hi (hsub i hq)))

theorem independentMod_of_coprime (D : OuterDesign q u N) (P : Fin N → Prop)
    (hg : Nat.Coprime c (q*u)) : D.IndependentMod P c := by
  intro z _ h i
  have hh : (c : Int) ∣ ((q*u : Nat) : Int) * z i := by
    rw [← D.dot_comb_Y]
    exact sum_dvd fun j => Int.dvd_mul_of_dvd_left (h j)
  apply Int.natAbs_dvd_natAbs.mp
  apply hg.dvd_of_dvd_mul_left
  rw [← Int.natAbs_natCast (q*u), ← Int.natAbs_mul]
  exact Int.natAbs_dvd_natAbs.mpr hh

theorem IndependentMod.mul (hr : D.IndependentMod P r) (hs : D.IndependentMod P s)
    (hp : 0 < r) : D.IndependentMod P (r*s) := by
  intro z hz h
  have hr' := hr z hz fun j =>
    Int.dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.dvd_mul_right _ _)) (h j)
  let y := fun i => z i / (r : Int)
  have he : z = smulInt (r : Int) y := funext fun i => (Int.mul_ediv_cancel' (hr' i)).symm
  have hy : ∀ i, ¬ P i → y i = 0 := fun i hi => by simp [y, hz i hi]
  have hdiv : ∀ j, (s : Int) ∣ linCombInt y D.Y j := by
    intro j
    have hh := h j
    rw [he, scale_comb, smulInt, Int.natCast_mul] at hh
    exact Int.dvd_of_mul_dvd_mul_left (by omega) hh
  intro i
  rw [he, smulInt, Int.natCast_mul]
  exact Int.mul_dvd_mul_left _ (hs y hy hdiv i)

/-- Only primes shared by the denominator and the outer row weight
need a rank test. -/
theorem independentMod_of_primes (D : OuterDesign q u N) (P : Fin N → Prop)
    (hc : 0 < c) (h : ∀ r, Prime r → r ∣ c → r ∣ q*u → D.IndependentMod P r) :
    D.IndependentMod P c := by
  induction c using Nat.strongRecOn with
  | ind c ih =>
    by_cases he : c = 1
    · subst c
      exact D.independentMod_of_coprime P (Nat.coprime_one_left _)
    obtain ⟨r, hr, s, rfl⟩ := exists_prime_factor (show 1 < c by omega)
    have hs := Nat.pos_of_mul_pos_left hc
    have hlt : s < r*s := by
      simpa using Nat.mul_lt_mul_of_pos_right hr.1 hs
    have hrank : D.IndependentMod P r := by
      by_cases hd : r ∣ q*u
      · exact h r hr (Nat.dvd_mul_right _ _) hd
      · exact D.independentMod_of_coprime P (hr.coprime_of_not_dvd hd)
    exact hrank.mul (ih s hlt hs fun t ht hts =>
      h t ht (Nat.dvd_trans hts (Nat.dvd_mul_left _ _))) hr.pos

end FJ.Combinatorics.PartialHadamards.OuterDesign
