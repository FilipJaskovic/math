import FJ.Combinatorics.PartialHadamards.SlicesBasic

/-!
# A test on complementary columns

A vanishing entry propagates to all outside columns by parity.
The slice equations then give a constant linear combination of the
selected core rows on their complement.
-/
namespace FJ.Combinatorics.PartialHadamards.Slices

open FJ.Lattices.LongShadows OuterDesign.Separation

variable {N u c : Nat} {D : OuterDesign 27 u N} {K : Fin N → SkewCore 27}
  {T : Fin 27 → Prop} {v : IntVec (N*27)}

def Over (T : Fin 27 → Prop) (i : Fin (N*27)) : Prop := T (innerIndex i)

/-- The selected rows, augmented by the constant row, are independent
on the complementary columns when the complement is nonempty. -/
def Independent (A : SkewCore 27) (T : Fin 27 → Prop) : Prop :=
  ∀ y, Supported T y → ∀ a : Int, (∀ k, ¬T k → linCombInt y A.Q k = a) → y = zeroInt _

theorem Supported.mono {m : Nat} {P Q : Fin m → Prop} {w : IntVec m}
    (h : Supported P w) (hs : ∀ i, P i → Q i) : Supported Q w :=
  fun i hi => h i (fun hp => hi (hs i hp))

theorem Supported.entry (h : Supported (Over T) v) (i : Fin N) (k : Fin 27) (hk : ¬T k) :
    v (pairIndex i k) = 0 := h _ (by simpa [Over] using hk)

theorem slice_supported (h : Supported (Over T) v) (i : Fin N) :
    Supported T (fun k => v (pairIndex i k)) := h.entry i

theorem outside_X_entry (D : OuterDesign 27 u N) (K : Fin N → SkewCore 27)
    {i j : Fin (N*27)} (hi : Over T i) (hj : ¬Over T j) :
    (D.growRow K).X i j = 0 := by
  cases i using pairIndex_cases with
  | pair i a =>
    cases j using pairIndex_cases with
    | pair j b =>
      simp only [Over, innerIndex_pairIndex] at hi hj
      rw [D.growRow_X, if_neg (show b ≠ a from fun h => hj (h ▸ hi))]

theorem outside_Y_entry (D : OuterDesign 27 u N) (K : Fin N → SkewCore 27)
    {i j : Fin (N*27)} (hi : Over T i) (hj : ¬Over T j) :
    (D.growRow K).Y i j = 1 ∨ (D.growRow K).Y i j = -1 := by
  have hh := (D.growRow K).complementary i j
  rw [outside_X_entry D K hi hj] at hh
  omega

theorem outside_X (D : OuterDesign 27 u N) (K : Fin N → SkewCore 27)
    (hv : Supported (Over T) v) {j : Fin (N*27)} (hj : ¬Over T j) :
    linCombInt v (D.growRow K).X j = 0 := by
  apply sumFinInt_zero
  intro i
  by_cases hi : Over T i
  · rw [outside_X_entry D K hi hj, Int.mul_zero]
  · rw [hv i hi, Int.zero_mul]

theorem zero_of_even {a x : Int} (ha : a%2 = 1) (ht : Ternary c x)
    (hd : (c : Int) * 2 ∣ a * x) : x = 0 := by
  by_cases hc : (c : Int) = 0
  · unfold Ternary Sign at ht
    omega
  have h : ¬ (c : Int) * 2 ∣ a * c := by
    intro he
    rw [Int.mul_comm a] at he
    have := Int.dvd_of_mul_dvd_mul_left hc he
    omega
  rcases ht with he | he | he
  · exact he
  · exact False.elim (h (he ▸ hd))
  · rw [he, Int.mul_neg] at hd
    exact False.elim (h (Int.dvd_neg.mp hd))

/-- The denominator of every coefficient divides the odd weight.
Hence a zero propagates to any column with the same parities. -/
theorem parity_zero {m : Nat} {a : Int} {M : Fin m → IntVec m} {w : IntVec m}
    {j k : Fin m} (ha : a%2 = 1) (hd : ∀ i, (c : Int) ∣ a * w i)
    (hp : ∀ i, w i ≠ 0 → 2 ∣ M i j - M i k)
    (ht : Ternary c (linCombInt w M j)) (he : linCombInt w M k = 0) :
    linCombInt w M j = 0 := by
  apply zero_of_even ha ht
  rw [← Int.sub_zero (linCombInt w M j), ← he, linCombInt, linCombInt,
    ← sumFinInt_sub, ← sumFinInt_mul_left]
  apply sum_dvd
  intro i
  by_cases hi : w i = 0
  · simp [hi]
  · rw [← Int.mul_sub, ← Int.mul_assoc]
    exact Int.mul_dvd_mul (hd i) (hp i hi)

theorem outside_zero (hu : u%2 = 1) (hv : Supported (Over T) v)
    (ht : ∀ j, Ternary c (linCombInt v (D.growRow K).Y j)) {k : Fin (N*27)}
    (hk : ¬Over T k) (he : linCombInt v (D.growRow K).Y k = 0)
    (j : Fin (N*27)) (hj : ¬Over T j) : linCombInt v (D.growRow K).Y j = 0 := by
  refine parity_zero (by omega) (integral_of_ternary ht) ?_ (ht j) he
  intro i hi
  have hi' : Over T i := Classical.byContradiction fun h => hi (hv i h)
  have := outside_Y_entry D K hi' hj
  have := outside_Y_entry D K hi' hk
  omega

theorem injective_Y (D : OuterDesign 27 u N) (hu : 0 < u) {x y : IntVec N}
    (h : linCombInt x D.Y = linCombInt y D.Y) : x = y := by
  funext i
  have he := congrArg (fun z => dotI z (D.Y i)) h
  simp only [D.dot_comb_Y] at he
  exact Int.eq_of_mul_eq_mul_left (by omega) he

/-- After parity propagation the restriction test needs only the zero
equations and the row independence of the cores. -/
theorem zero_of_outside (hu : 0 < u) (hind : ∀ i, Independent (K i) T)
    (hT : ∃ k, ¬T k) (hv : Supported (Over T) v)
    (he : ∀ j, ¬Over T j → linCombInt v (D.growRow K).Y j = 0) : v = zeroInt _ := by
  obtain ⟨k, hk⟩ := hT
  have hc : ∀ l, ¬T l → sliceCore K v l = sliceCore K v k := by
    intro l hl
    apply injective_Y D hu
    funext j
    have h₁ := he (pairIndex j k) (by simpa [Over] using hk)
    have h₂ := he (pairIndex j l) (by simpa [Over] using hl)
    rw [D.growRow_comb_Y] at h₁ h₂
    omega
  funext t
  cases t using pairIndex_cases with
  | pair i b =>
    have h := hind i _ (slice_supported hv i) (sliceCore K v k i)
      (fun l hl => congrFun (hc l hl) i)
    exact congrFun h b

/-- The complementary column test for a single vanishing position. -/
theorem cut (hs : OuterParameters 7 27 u N) (hind : ∀ i, Independent (K i) T)
    (hv : Supported (Over T) v) (ht : ∀ j, Ternary c (linCombInt v (D.growRow K).Y j))
    {k : Fin (N*27)} (hk : ¬Over T k) (he : linCombInt v (D.growRow K).Y k = 0) :
    v = zeroInt _ :=
  zero_of_outside hs.u_pos hind ⟨innerIndex k, hk⟩ hv (outside_zero hs.u_odd hv ht hk he)

end FJ.Combinatorics.PartialHadamards.Slices
