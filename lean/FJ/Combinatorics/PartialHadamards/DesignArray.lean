import FJ.Combinatorics.PartialHadamards.DesignCertificates
import FJ.Combinatorics.PartialHadamards.DesignSeeds

/-!
# Width 28 from a Baumert–Hall array

Use the order-seven skew core on the first coefficient and the three
symmetric sign matrices on the other coefficients. Orthogonality comes
from pairwise cancellation of the cross terms, independently of the size
of the given array.
-/
namespace FJ.Combinatorics.PartialHadamards.BaumertHall

open FJ.Lattices.LongShadows

/-- The order-seven matrix multiplying coefficient `t` in the second matrix. -/
def tile (t : Fin 4) (x y : Fin 7) : Int :=
  if t = 0 then core7.Q x y
  else if (x.val + y.val) % 7 = t.val ∨ (x.val + y.val) % 7 = 7 - t.val then -1 else 1

@[simp] theorem tile_zero (x y : Fin 7) : tile 0 x y = core7.Q x y := rfl

theorem tile_sign (t : Fin 4) (ht : t ≠ 0) (x y : Fin 7) :
    tile t x y = 1 ∨ tile t x y = -1 := by
  rw [tile, if_neg ht]
  split <;> simp

theorem tile_symm (t : Fin 4) (ht : t ≠ 0) (x y : Fin 7) : tile t x y = tile t y x := by
  simp only [tile, if_neg ht, Nat.add_comm x.val y.val]

theorem tile_mixed : ∀ t s x y, dotI (tile t x) (tile s y) = dotI (tile s x) (tile t y) := by
  decide +kernel

theorem tile_gram : ∀ x y, sumFinInt (fun t => dotI (tile t x) (tile t y)) =
    if x = y then 27 else 0 := by decide +kernel

variable {a n m : Nat}

private def sumRows (f : Fin m → IntVec n) : IntVec n :=
  fun i => sumFinInt fun t => f t i

private theorem dot_sumRows_left (f : Fin m → IntVec n) (x : IntVec n) :
    dotI (sumRows f) x = sumFinInt (fun t => dotI (f t) x) := by
  simp only [dotI, sumRows, ← sumFinInt_mul_right]
  rw [sumFinInt_swap]

private theorem dot_sumRows_right (x : IntVec n) (f : Fin m → IntVec n) :
    dotI x (sumRows f) = sumFinInt (fun t => dotI x (f t)) := by
  rw [dotI_comm, dot_sumRows_left]
  exact sumFinInt_congr fun t => dotI_comm _ _

/-- Sum over a square array whose off-diagonal terms cancel in pairs. -/
private theorem sum_skew_off (f : Fin n → IntVec n)
    (h : ∀ i j, i ≠ j → f i j + f j i = 0) :
    sumFinInt (fun i => sumFinInt fun j => f i j) = sumFinInt (fun i => f i i) := by
  have e (i : Fin n) : sumFinInt (fun j => f i j) + sumFinInt (fun j => f j i) = f i i + f i i := by
    rw [← sumFinInt_add]
    refine Eq.trans ?_ (sumFinInt_single i (fun j => f j j + f j j))
    apply sumFinInt_congr
    intro j
    by_cases hij : j = i
    · simp [hij]
    · rw [if_neg hij, h i j (Ne.symm hij)]
  have he := sumFinInt_congr e
  rw [sumFinInt_add, sumFinInt_add, ← sumFinInt_swap f] at he
  omega

variable (B : BaumertHall a)

private def first (i : Fin (4*a)) (x : Fin 7) : IntVec ((4*a)*7) :=
  scaledBlocks (B.A 0 i) fun _ => unitInt x

private def term (i : Fin (4*a)) (x : Fin 7) (t : Fin 4) : IntVec ((4*a)*7) :=
  scaledBlocks (B.A t i) fun _ => tile t x

private def second (i : Fin (4*a)) (x : Fin 7) : IntVec ((4*a)*7) :=
  sumRows (B.term i x)

private theorem XX (i j : Fin (4*a)) (x y : Fin 7) :
    dotI (B.first i x) (B.first j y) =
      if pairIndex i x = pairIndex j y then (a : Int) else 0 := by
  rw [first, first, dotI_tensor, B.gram, dotI_unit_left]
  by_cases e : i = j <;> by_cases h : x = y <;> simp [e, h, unitInt]

private theorem YY (i j : Fin (4*a)) (x y : Fin 7) :
    dotI (B.second i x) (B.second j y) =
      if pairIndex i x = pairIndex j y then ((27*a : Nat) : Int) else 0 := by
  simp only [second, dot_sumRows_left, dot_sumRows_right, term, dotI_tensor]
  let f (t s : Fin 4) := dotI (B.A t i) (B.A s j) * dotI (tile t x) (tile s y)
  have he (t s : Fin 4) (hts : t ≠ s) : f t s + f s t = 0 := by
    unfold f
    rw [tile_mixed s t, ← Int.add_mul, B.mixed t s hts, Int.zero_mul]
  rw [← sumFinInt_swap f, sum_skew_off f he]
  simp only [f, B.gram, sumFinInt_mul_left, tile_gram]
  by_cases e : i = j <;> by_cases h : x = y <;> simp [e, h, Int.mul_comm]

private theorem XY (i j : Fin (4*a)) (x y : Fin 7) :
    dotI (B.first i x) (B.second j y) + dotI (B.second i x) (B.first j y) = 0 := by
  rw [second, second, dot_sumRows_right, dot_sumRows_left, ← sumFinInt_add]
  apply sumFinInt_zero
  intro t
  simp only [first, term, dotI_tensor, dotI_unit_left, dotI_unit_right]
  by_cases ht : t = 0
  · subst t
    rw [tile_zero, tile_zero, core7.skew y x, Int.mul_neg]
    omega
  · rw [tile_symm t ht y x, ← Int.add_mul, B.mixed 0 t (Ne.symm ht), Int.zero_mul]

private theorem first_entry (i j : Fin (4*a)) (x y : Fin 7) :
    B.first i x (pairIndex j y) = if y = x then B.A 0 i j else 0 := by
  by_cases h : y = x <;> simp [first, unitInt, h]

private theorem second_entry (i j : Fin (4*a)) (x y : Fin 7) :
    B.second i x (pairIndex j y) = sumFinInt (fun t => B.A t i j * tile t x y) := by
  simp only [second, sumRows, term, scaledBlocks_entry]

private theorem second_block (i j : Fin (4*a)) (x y : Fin 7) (t : Fin 4)
    (h : ∀ s, s ≠ t → B.A s i j = 0) :
    B.second i x (pairIndex j y) = B.A t i j * tile t x y := by
  rw [B.second_entry]
  refine Eq.trans ?_ (sumFinInt_single t (fun s => B.A s i j * tile s x y))
  apply sumFinInt_congr
  intro s
  by_cases hs : s = t
  · rw [if_pos hs]
  · rw [if_neg hs, h s hs, Int.zero_mul]

private theorem complementary (i j : Fin (4*a)) (x y : Fin 7) :
    let a := B.first i x (pairIndex j y)
    let b := B.second i x (pairIndex j y)
    ((a = 1 ∨ a = -1) ∧ b = 0) ∨ (a = 0 ∧ (b = 1 ∨ b = -1)) := by
  obtain ⟨t, hs, h⟩ := B.support i j
  simp only [B.first_entry, B.second_block i j x y t h]
  by_cases ht : t = 0
  · subst t
    rw [tile_zero]
    by_cases he : y = x
    · subst y
      simp [hs]
    · rcases hs with hs | hs <;> rcases core7.offDiag x y (Ne.symm he) with hq | hq <;>
        simp [hs, he, hq]
  · rcases hs with hs | hs <;> rcases tile_sign t ht x y with hq | hq <;>
      simp [h 0 (Ne.symm ht), hs, hq]

/-- Initial pair for `q=27`, in the consecutive seven-column blocks of the array. -/
def seed : OuterDesign 27 a ((4*a)*7) where
  X i := B.first (outerIndex i) (innerIndex i)
  Y i := B.second (outerIndex i) (innerIndex i)
  complementary i j := by
    simpa only [pairIndex_outer_inner] using B.complementary
      (outerIndex i) (outerIndex j) (innerIndex i) (innerIndex j)
  XX i j := by
    simpa only [pairIndex_outer_inner] using B.XX
      (outerIndex i) (outerIndex j) (innerIndex i) (innerIndex j)
  YY i j := by
    simpa only [pairIndex_outer_inner] using B.YY
      (outerIndex i) (outerIndex j) (innerIndex i) (innerIndex j)
  XY i j := B.XY (outerIndex i) (outerIndex j) (innerIndex i) (innerIndex j)

@[simp] theorem seed_X (i : Fin (4*a)) (x : Fin 7) (j : Fin (4*a)) (y : Fin 7) :
    B.seed.X (pairIndex i x) (pairIndex j y) = if y = x then B.A 0 i j else 0 := by
  simp only [seed, outerIndex_pairIndex, innerIndex_pairIndex, first_entry]

@[simp] theorem seed_Y (i : Fin (4*a)) (x : Fin 7) (j : Fin (4*a)) (y : Fin 7) :
    B.seed.Y (pairIndex i x) (pairIndex j y) = sumFinInt (fun t => B.A t i j * tile t x y) := by
  simp only [seed, outerIndex_pairIndex, innerIndex_pairIndex, second_entry]

theorem seed_Y_block (i : Fin (4*a)) (x : Fin 7) (j : Fin (4*a)) (y : Fin 7) (t : Fin 4)
    (h : ∀ s, s ≠ t → B.A s i j = 0) :
    B.seed.Y (pairIndex i x) (pairIndex j y) = B.A t i j * tile t x y := by
  simp only [seed, outerIndex_pairIndex, innerIndex_pairIndex]
  exact B.second_block i j x y t h

theorem seed_parameters (ha : 0 < a) (ho : a%2 = 1) : OuterParameters 7 27 a ((4*a)*7) :=
  ⟨rfl, by decide, rfl, ha, ho, by omega⟩

end FJ.Combinatorics.PartialHadamards.BaumertHall
