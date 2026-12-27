import FJ.Combinatorics.PartialHadamards.DesignCore

/-!
# The two recursive constructions

`growRow` and `growCol` allow independent choices of skew cores along rows
and columns, respectively. Both constructions use the same three matrices
`A, B, C`. The two cases differ only in the proof of `weighted_YY`.
-/
namespace FJ.Combinatorics.PartialHadamards

open FJ.Lattices.LongShadows

variable {q u N : Nat}

/-- Reduce a statement on a block coordinate to a statement on the two indices. -/
@[elab_as_elim] theorem pairIndex_cases {motive : Fin (N*q) → Prop} (x : Fin (N*q))
    (pair : ∀ i j, motive (pairIndex i j)) : motive x := by
  simpa only [pairIndex_outer_inner] using pair (outerIndex x) (innerIndex x)

/-- Row with `j`-th block a scalar `x j` times a length-`q` vector. -/
def scaledBlocks (x : IntVec N) (f : Fin N → IntVec q) : IntVec (N*q) :=
  fun k => x (outerIndex k) * f (outerIndex k) (innerIndex k)

@[simp] theorem scaledBlocks_entry (x : IntVec N) (f : Fin N → IntVec q)
    (j : Fin N) (b : Fin q) : scaledBlocks x f (pairIndex j b) = x j * f j b := by
  simp only [scaledBlocks, outerIndex_pairIndex, innerIndex_pairIndex]

theorem dotI_scaledBlocks (x y : IntVec N) (f g : Fin N → IntVec q) :
    dotI (scaledBlocks x f) (scaledBlocks y g) =
      sumFinInt fun j => x j * y j * dotI (f j) (g j) := by
  rw [dotI, sumFinInt_prod]
  apply sumFinInt_congr
  intro j
  rw [dotI, ← sumFinInt_mul_left]
  apply sumFinInt_congr
  intro b
  rw [scaledBlocks_entry, scaledBlocks_entry]
  ac_rfl

theorem dotI_tensor (x y : IntVec N) (v w : IntVec q) :
    dotI (scaledBlocks x (fun _ => v)) (scaledBlocks y (fun _ => w)) = dotI x y * dotI v w := by
  rw [dotI_scaledBlocks, sumFinInt_mul_right]
  rfl

namespace OuterDesign

variable (D : OuterDesign q u N) (K : Fin N → Fin N → SkewCore q)

private def Aligned (K : Fin N → Fin N → SkewCore q) : Prop :=
  (∀ i k j, K i j = K k j) ∨ ∀ i j k, K i j = K i k

/--
A block product whose local factor is constant on equal cores.
In the column case the two cores agree. In the row case the local factor
is independent of the column, and products of distinct old rows vanish.
-/
private theorem weighted_YY (hK : Aligned K) (i k : Fin N)
    (F : SkewCore q → SkewCore q → Int) (v : Int) (hv : ∀ Q, F Q Q = v) :
    sumFinInt (fun j => D.Y i j * D.Y k j * F (K i j) (K k j)) =
      dotI (D.Y i) (D.Y k) * v := by
  rcases hK with hcol | hrow
  · rw [dotI, ← sumFinInt_mul_right]
    apply sumFinInt_congr
    intro j
    rw [hcol i k j, hv]
  · have h (j : Fin N) :
        D.Y i j * D.Y k j * F (K i j) (K k j) =
        D.Y i j * D.Y k j * F (K i i) (K k i) := by
      rw [hrow i j i, hrow k j i]
    rw [sumFinInt_congr h, sumFinInt_mul_right]
    change dotI (D.Y i) (D.Y k) * F (K i i) (K k i) = _
    by_cases e : i = k
    · subst k
      rw [hv]
    · rw [D.YY, if_neg e, Int.zero_mul, Int.zero_mul]

private def A (i : Fin N) (a : Fin q) : IntVec (N*q) :=
  scaledBlocks (D.Y i) (fun _ => unitInt a)

private def B (i : Fin N) : IntVec (N*q) :=
  scaledBlocks (D.X i) (fun _ => ones q)

private def C (i : Fin N) (a : Fin q) : IntVec (N*q) :=
  scaledBlocks (D.Y i) (fun j => (K i j).Q a)

private theorem AA (i k : Fin N) (a c : Fin q) :
    dotI (D.A i a) (D.A k c) =
      if pairIndex i a = pairIndex k c then ((q*u : Nat) : Int) else 0 := by
  rw [A, A, dotI_tensor, D.YY, dotI_unit_left]
  by_cases e : i = k <;> by_cases h : a = c <;> simp [e, h, unitInt]

private theorem BB (i k : Fin N) :
    dotI (D.B i) (D.B k) = dotI (D.X i) (D.X k) * (q : Int) := by
  rw [B, B, dotI_tensor, dotI_ones_left, sum_ones]

private theorem BC (i k : Fin N) (c : Fin q) : dotI (D.B i) (D.C K k c) = 0 := by
  rw [B, C, dotI_scaledBlocks]
  apply sumFinInt_zero
  intro j
  rw [dotI_ones_left, SkewCore.rowSum, Int.mul_zero]

private theorem CC (hK : Aligned K) (i k : Fin N) (a c : Fin q) :
    dotI (D.C K i a) (D.C K k c) =
      dotI (D.Y i) (D.Y k) * ((if a = c then (q : Int) else 0) - 1) := by
  rw [C, C, dotI_scaledBlocks]
  exact D.weighted_YY K hK i k (fun Q R => dotI (Q.Q a) (R.Q c)) _ (fun Q => Q.gram a c)

private theorem AB (i k : Fin N) (a c : Fin q) :
    dotI (D.A i a) (D.B k) + dotI (D.B i) (D.A k c) = 0 := by
  simp only [A, B, dotI_tensor, dotI_unit_left, dotI_unit_right, ones, Int.mul_one]
  rw [Int.add_comm, D.XY]

private theorem AC (hK : Aligned K) (i k : Fin N) (a c : Fin q) :
    dotI (D.A i a) (D.C K k c) + dotI (D.C K i a) (D.A k c) = 0 := by
  simp only [A, C, dotI_scaledBlocks, dotI_unit_left, dotI_unit_right]
  rw [← sumFinInt_add]
  simp only [← Int.mul_add]
  rw [D.weighted_YY K hK i k (fun Q R => R.Q c a + Q.Q a c) 0 (fun Q => by
    have := Q.skew c a
    omega), Int.mul_zero]

private theorem YY_grow (hK : Aligned K) (i k : Fin N) (a c : Fin q) :
    dotI (addInt (D.B i) (D.C K i a)) (addInt (D.B k) (D.C K k c)) =
      if pairIndex i a = pairIndex k c then ((q*(q*u) : Nat) : Int) else 0 := by
  rw [dotI_add_left, dotI_add_right, dotI_add_right, D.BB, D.BC,
    dotI_comm (D.C K i a) (D.B k), D.BC, D.CC K hK, D.XX, D.YY]
  by_cases e : i = k <;> by_cases h : a = c <;>
    simp [e, h] <;> grind

private theorem XY_grow (hK : Aligned K) (i k : Fin N) (a c : Fin q) :
    dotI (D.A i a) (addInt (D.B k) (D.C K k c)) +
      dotI (addInt (D.B i) (D.C K i a)) (D.A k c) = 0 := by
  rw [dotI_add_right, dotI_add_left]
  have := D.AB i k a c
  have := D.AC K hK i k a c
  omega

private theorem complementary_grow (i j : Fin N) (a b : Fin q) :
    let x := D.A i a (pairIndex j b)
    let y := addInt (D.B i) (D.C K i a) (pairIndex j b)
    ((x = 1 ∨ x = -1) ∧ y = 0) ∨ (x = 0 ∧ (y = 1 ∨ y = -1)) := by
  simp only [A, B, C, addInt, scaledBlocks_entry, unitInt, ones, Int.mul_one]
  rcases D.complementary i j with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · simp [hx, hy]
  · by_cases h : b = a
    · subst b
      simp [hx, hy]
    · have hq := (K i j).offDiag a b (Ne.symm h)
      rcases hy with hy | hy <;> rcases hq with hq | hq <;> simp [hx, hy, h, hq]

private def grow (hK : Aligned K) : OuterDesign q (q*u) (N*q) where
  X i := D.A (outerIndex i) (innerIndex i)
  Y i := addInt (D.B (outerIndex i)) (D.C K (outerIndex i) (innerIndex i))
  complementary i j := by
    simpa only [pairIndex_outer_inner] using D.complementary_grow K
      (outerIndex i) (outerIndex j) (innerIndex i) (innerIndex j)
  XX i k := by
    simpa only [pairIndex_outer_inner] using D.AA
      (outerIndex i) (outerIndex k) (innerIndex i) (innerIndex k)
  YY i k := by
    simpa only [pairIndex_outer_inner] using D.YY_grow K hK
      (outerIndex i) (outerIndex k) (innerIndex i) (innerIndex k)
  XY i k := D.XY_grow K hK (outerIndex i) (outerIndex k) (innerIndex i) (innerIndex k)

variable (Q : Fin N → SkewCore q)

/-- Column variant, with one skew core per old column. -/
def growCol : OuterDesign q (q*u) (N*q) :=
  D.grow (fun _ j => Q j) (Or.inl fun _ _ _ => rfl)

/-- Row variant, with one skew core per old row. -/
def growRow : OuterDesign q (q*u) (N*q) :=
  D.grow (fun i _ => Q i) (Or.inr fun _ _ _ => rfl)

@[simp] theorem growRow_X (i : Fin N) (a : Fin q) (j : Fin N) (b : Fin q) :
    (D.growRow Q).X (pairIndex i a) (pairIndex j b) = if b = a then D.Y i j else 0 := by
  by_cases h : b = a <;> simp [growRow, grow, A, unitInt, h]

@[simp] theorem growRow_Y (i : Fin N) (a : Fin q) (j : Fin N) (b : Fin q) :
    (D.growRow Q).Y (pairIndex i a) (pairIndex j b) = D.X i j + D.Y i j * (Q i).Q a b := by
  simp [growRow, grow, B, C, addInt, ones]

@[simp] theorem growCol_X (i : Fin N) (a : Fin q) (j : Fin N) (b : Fin q) :
    (D.growCol Q).X (pairIndex i a) (pairIndex j b) = if b = a then D.Y i j else 0 :=
  D.growRow_X Q i a j b

@[simp] theorem growCol_Y (i : Fin N) (a : Fin q) (j : Fin N) (b : Fin q) :
    (D.growCol Q).Y (pairIndex i a) (pairIndex j b) = D.X i j + D.Y i j * (Q j).Q a b := by
  simp [growCol, grow, B, C, addInt, ones]

end OuterDesign
end FJ.Combinatorics.PartialHadamards
