import FJ.Combinatorics.PartialHadamards.DesignGrow
import FJ.Combinatorics.PartialHadamards.SeparationRank

/-!
# Slices and integral transforms

All coordinates are integer numerators with a common denominator. The slice
formulas apply to any integer vector before taking residues. This avoids
choosing representatives modulo the primes of the outer row weight.
-/
namespace FJ.Combinatorics.PartialHadamards

open FJ.Lattices.LongShadows

variable {p q u N : Nat}

/-- Restrict to one value of the last index. -/
def slice (v : IntVec (N*q)) (k : Fin q) : IntVec N := fun i => v (pairIndex i k)

def sliceSum (v : IntVec (N*q)) : IntVec N := fun i => sumFinInt fun k => slice v k i

/-- The `d_k` of the row variant. -/
def sliceCore (K : Fin N → SkewCore q) (v : IntVec (N*q)) (k : Fin q) : IntVec N :=
  fun i => sumFinInt fun a => slice v a i * (K i).Q a k

theorem OuterParameters.grow (h : OuterParameters p q u N) :
    OuterParameters p q (q*u) (N*q) where
  width := h.width
  p_ge := h.p_ge
  p_odd := h.p_odd
  u_pos := h.b_pos
  u_odd := by
    have hq : q%2 = 1 := by have := h.width; omega
    rw [Nat.mul_mod, hq, h.u_odd]
  order := h.size

namespace OuterDesign

variable (D : OuterDesign q u N) (K : Fin N → SkewCore q) (v : IntVec (N*q))

theorem growRow_comb_X (j : Fin N) (k : Fin q) :
    linCombInt v (D.growRow K).X (pairIndex j k) = linCombInt (slice v k) D.Y j := by
  rw [linCombInt, sumFinInt_prod, linCombInt]
  apply sumFinInt_congr
  intro i
  refine Eq.trans ?_ (sumFinInt_single k (fun a => slice v a i * D.Y i j))
  apply sumFinInt_congr
  intro a
  by_cases h : k = a
  · simp [h, slice]
  · simp [h, Ne.symm h]

theorem growCol_comb_X (j : Fin N) (k : Fin q) :
    linCombInt v (D.growCol K).X (pairIndex j k) = linCombInt (slice v k) D.Y j :=
  D.growRow_comb_X K v j k

theorem growRow_comb_Y (j : Fin N) (k : Fin q) :
    linCombInt v (D.growRow K).Y (pairIndex j k) =
      linCombInt (sliceSum v) D.X j + linCombInt (sliceCore K v k) D.Y j := by
  rw [linCombInt, sumFinInt_prod, linCombInt, linCombInt, ← sumFinInt_add]
  apply sumFinInt_congr
  intro i
  rw [sliceSum, sliceCore, ← sumFinInt_mul_right, ← sumFinInt_mul_right, ← sumFinInt_add]
  apply sumFinInt_congr
  intro a
  rw [growRow_Y, slice, Int.mul_add]
  ac_rfl

theorem growRow_slice_X (k : Fin q) :
    slice (linCombInt v (D.growRow K).X) k = linCombInt (slice v k) D.Y :=
  funext fun j => D.growRow_comb_X K v j k

theorem growRow_slice_Y (k : Fin q) :
    slice (linCombInt v (D.growRow K).Y) k =
      addInt (linCombInt (sliceSum v) D.X) (linCombInt (sliceCore K v k) D.Y) :=
  funext fun j => D.growRow_comb_Y K v j k

/-- In a block column all old rows share the same core. -/
theorem growCol_comb_Y (j : Fin N) (k : Fin q) :
    linCombInt v (D.growCol K).Y (pairIndex j k) =
      linCombInt (sliceSum v) D.X j +
      linCombInt (fun a => linCombInt (slice v a) D.Y j) (K j).Q k := by
  rw [linCombInt, sumFinInt_prod]
  simp only [growCol_Y, Int.mul_add, sumFinInt_add]
  congr 1
  · simp only [linCombInt, sliceSum, slice, sumFinInt_mul_right]
  · rw [sumFinInt_swap, linCombInt]
    apply sumFinInt_congr
    intro a
    rw [linCombInt, ← sumFinInt_mul_right]
    apply sumFinInt_congr
    intro i
    rw [slice, Int.mul_assoc]

/-- Joint integrality of the two transforms implies integrality of the input. -/
def BaseIntegral (I : Fin N → Prop) : Prop :=
  ∀ c : Nat, 0 < c → ∀ v : IntVec N, (∀ i, ¬I i → v i = 0) →
    (∀ j, (c : Int) ∣ linCombInt v D.X j) → (∀ j, (c : Int) ∣ linCombInt v D.Y j) →
    ∀ i, (c : Int) ∣ v i

theorem baseIntegral_of_primes (I : Fin N → Prop)
    (h : ∀ r, Prime r → r ∣ q*u → D.IndependentMod I r) : D.BaseIntegral I := by
  intro c hc v hs _ hy
  exact D.independentMod_of_primes I hc (fun r hr _ => h r hr) v hs hy

theorem BaseIntegral.mono {D : OuterDesign q u N} {I J : Fin N → Prop}
    (h : D.BaseIntegral I) (hs : ∀ i, J i → I i) : D.BaseIntegral J :=
  fun c hc v hv => h c hc v (fun i hi => hv i fun hj => hi (hs i hj))

end OuterDesign

/-- At `a = 1` the first transform is the identity. -/
theorem SkewCore.seed_baseIntegral (K : SkewCore q) (I : Fin (q+1) → Prop) :
    K.seed.BaseIntegral I := by
  intro c _ v _ hx _ i
  have he : linCombInt v K.seed.X i = v i := by
    refine Eq.trans ?_ (sumFinInt_single i v)
    apply sumFinInt_congr
    intro j
    by_cases h : j = i
    · simp [SkewCore.seed, h, unitInt]
    · simp [SkewCore.seed, h, Ne.symm h, unitInt]
  rw [← he]
  exact hx i

end FJ.Combinatorics.PartialHadamards
