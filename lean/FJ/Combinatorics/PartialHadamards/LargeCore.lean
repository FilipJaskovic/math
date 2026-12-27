import FJ.Combinatorics.PartialHadamards.SlicesCore
import FJ.Combinatorics.PartialHadamards.SlicesBasic

/-!
# A restriction on the 27-coordinate core

For the first test, a linear combination of the eleven outside rows gives
one equation on seven ternary entries. Its seven coefficients have distinct
subset sums. A left inverse on the remaining nine entries finishes the
test. All certificates below are checked on the actual rows of the core.
-/

namespace FJ.Combinatorics.PartialHadamards.Large

open FJ.Lattices.LongShadows Slices

/-- Allowed last indices in the sixteen-position construction. -/
def lastIndices : List Nat := [1,2,4,5,6,8,9,11,12,17,19,20,21,23,25,26]

def T (i : Fin 27) : Prop := i.val ∈ lastIndices

instance : DecidablePred T := fun i => inferInstanceAs (Decidable (i.val ∈ lastIndices))

theorem T_count : lastIndices.length = 16 ∧ lastIndices.Nodup ∧ ∀ i ∈ lastIndices, i < 27 := by
  decide +kernel

theorem zero_outside : ¬T 0 := by decide +kernel

def trit (t : Fin 3) : Int := (t.val : Int) - 1

def digit (x : Int) : Fin 3 := ⟨((x+1)%3).toNat, by omega⟩

theorem trit_digit {x : Int} (h : Ternary 1 x) : trit (digit x) = x := by
  unfold Ternary Sign at h
  simp only [trit, digit]
  omega

variable {z : IntVec 27}

theorem dot_on_support {a b : IntVec 27} (hz : Supported T z)
    (h : ∀ i, T i → a i = b i) : dotI a z = dotI b z := by
  apply sumFinInt_congr
  intro i
  by_cases hi : T i
  · rw [h i hi]
  · rw [hz i hi, Int.mul_zero, Int.mul_zero]

private theorem vanish {d : Int} (h : ∀ i, ¬T i → dotI (G.Q i) z = d)
    {c : IntVec 27} (hc : sumFinInt c = 0) (hs : ∀ i, T i → c i = 0) :
    dotI (linCombInt c G.Q) z = 0 := by
  rw [dotI_linComb_left, sumFinInt_congr (g := fun i => c i * d) (fun i => by
    by_cases hi : T i
    · rw [hs i hi, Int.zero_mul, Int.zero_mul]
    · rw [h i hi]), sumFinInt_mul_right, hc, Int.zero_mul]

/-- Linear combination of the outside rows whose restriction has seven
nonzero entries. The coefficients add to zero. -/
private def first (i : Fin 27) : Int :=
  [7,0,0,15,0,0,0,-18,0,0,-28,0,0,12,-23,35,9,0,-15,0,0,0,19,0,-13,0,0][i.val]

private def seven : IntVec 27 :=
  smulInt 2 (addInt (smulInt 22 (unitInt 1))
    (addInt (smulInt 41 (unitInt 5))
    (addInt (smulInt (-97) (unitInt 6))
    (addInt (smulInt 23 (unitInt 9))
    (addInt (smulInt (-10) (unitInt 20))
    (addInt (smulInt (-20) (unitInt 23)) (smulInt 17 (unitInt 25))))))))

private theorem first_ok :
    sumFinInt first = 0 ∧ (∀ i, T i → first i = 0) ∧
      ∀ j, T j → linCombInt first G.Q j = seven j := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
private theorem seven_test : ∀ a b c d e f g : Fin 3,
    22*trit a + 41*trit b - 97*trit c + 23*trit d - 10*trit e - 20*trit f + 17*trit g = 0 →
    trit a = 0 ∧ trit b = 0 ∧ trit c = 0 ∧ trit d = 0 ∧
      trit e = 0 ∧ trit f = 0 ∧ trit g = 0 := by
  decide +kernel

private def S (i : Fin 27) : Prop :=
  i = 1 ∨ i = 5 ∨ i = 6 ∨ i = 9 ∨ i = 20 ∨ i = 23 ∨ i = 25

private instance : DecidablePred S := fun i => by unfold S; infer_instance

private theorem seven_zero (hz : Supported T z) (ht : ∀ i, Ternary 1 (z i))
    {d : Int} (h : ∀ i, ¬T i → dotI (G.Q i) z = d) : ∀ i, S i → z i = 0 := by
  obtain ⟨hs, hc, he⟩ := first_ok
  have h0 := vanish h hs hc
  rw [dot_on_support hz he] at h0
  simp only [seven, dotI_smul_left, dotI_add_left, dotI_unit_left] at h0
  have hv := seven_test (digit (z 1)) (digit (z 5)) (digit (z 6)) (digit (z 9))
    (digit (z 20)) (digit (z 23)) (digit (z 25))
  simp only [fun i => trit_digit (ht i)] at hv
  obtain ⟨h1,h5,h6,h9,h20,h23,h25⟩ := hv (by omega)
  intro i hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

/-- Left inverse, multiplied by 18, on the remaining coordinates. -/
private def inverse (i j : Fin 27) : Int :=
  match i.val with
  | 2  => [1,0,0,6,0,0,0,0,0,0,-4,0,0,3,-2,5,0,0,-6,0,0,0,4,0,-7,0,0][j.val]
  | 4  => [4,0,0,6,0,0,0,-9,0,0,-7,0,0,3,-8,11,0,0,-6,0,0,0,7,0,-1,0,0][j.val]
  | 8  => [2,0,0,-6,0,0,0,0,0,0,1,0,0,-3,5,-8,0,0,6,0,0,0,-1,0,4,0,0][j.val]
  | 11 => [3,0,0,0,0,0,0,0,0,0,-3,0,0,0,-6,6,0,0,0,0,0,0,3,0,-3,0,0][j.val]
  | 12 => [-3,0,0,-9,0,0,0,9,0,0,12,0,0,0,6,-15,0,0,0,0,0,0,-3,0,3,0,0][j.val]
  | 17 => [-6,0,0,-9,0,0,0,9,0,0,15,0,0,-9,12,-21,0,0,9,0,0,0,-6,0,6,0,0][j.val]
  | 19 => [1,0,0,-3,0,0,0,0,0,0,5,0,0,-6,7,-4,0,0,3,0,0,0,-5,0,2,0,0][j.val]
  | 21 => [-2,0,0,-3,0,0,0,0,0,0,-1,0,0,-6,4,-1,0,0,3,0,0,0,1,0,5,0,0][j.val]
  | 26 => [0,0,0,-9,0,0,0,9,0,0,9,0,0,-9,9,-18,0,0,9,0,0,0,-9,0,9,0,0][j.val]
  | _ => 0

set_option maxHeartbeats 3000000 in
private theorem inverse_ok : ∀ i, T i → ¬S i →
    sumFinInt (inverse i) = 0 ∧ (∀ j, T j → inverse i j = 0) ∧
    ∀ j, T j → ¬S j → linCombInt (inverse i) G.Q j = smulInt 18 (unitInt i) j := by
  decide +kernel

/-- Lemma 12.1(1). A ternary vector on `T` whose transform is constant
off `T` must vanish. -/
theorem core_one (hz : Supported T z) (ht : ∀ i, Ternary 1 (z i))
    {d : Int} (h : ∀ i, ¬T i → dotI (G.Q i) z = d) : z = zeroInt 27 := by
  have hs := seven_zero hz ht h
  funext i
  by_cases hi : T i
  · by_cases hi' : S i
    · exact hs i hi'
    obtain ⟨hc, hw, he⟩ := inverse_ok i hi hi'
    have h0 := vanish h hc hw
    have hval : dotI (linCombInt (inverse i) G.Q) z = dotI (smulInt 18 (unitInt i)) z := by
      apply sumFinInt_congr
      intro j
      by_cases hj : T j
      · by_cases hj' : S j
        · rw [hs j hj', Int.mul_zero, Int.mul_zero]
        · rw [he j hj hj']
      · rw [hz j hj, Int.mul_zero, Int.mul_zero]
    rw [hval, dotI_smul_left, dotI_unit_left] at h0
    unfold zeroInt
    omega
  · exact hz i hi

end FJ.Combinatorics.PartialHadamards.Large
