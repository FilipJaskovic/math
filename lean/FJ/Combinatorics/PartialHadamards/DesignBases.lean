import FJ.Combinatorics.PartialHadamards.DesignRanks

/-!
# Four disjoint column bases at each stage

Work with the left kernel of each proposed square submatrix. The constant
combination in one field first forces all inner sums to vanish. The old
column bases then remove the outer index from each core equation.
-/
namespace FJ.Combinatorics.PartialHadamards

open FJ.Lattices.LongShadows OuterDesign.Separation

variable {N r u : Nat}

/-- The eight-column field of a line removes the constant term. -/
private theorem CoreCertificate.remove_constant (C : CoreCertificate) (l : Fin 4) :
    ∃ t, ∀ (c : Int) (w : IntVec 26),
      (∀ j, C.which l j = t → (3 : Int) ∣ c +
        sumFinInt (fun a => w a * (C.K t).Q a.castSucc (C.col l j))) →
      (3 : Int) ∣ sumFinInt w := by
  obtain ⟨t, z, hs, hz, he⟩ := C.constants l
  refine ⟨t, ?_⟩
  intro c w h
  have hd : (3 : Int) ∣ sumFinInt (fun j => z j * (c +
      sumFinInt (fun a => w a * (C.K t).Q a.castSucc (C.col l j)))) := by
    apply sum_dvd
    intro j
    by_cases hj : C.which l j = t
    · exact Int.dvd_mul_of_dvd_right (h j hj)
    · rw [hs j hj, Int.zero_mul]
      exact Int.dvd_zero _
  let f (a : Fin 26) := sumFinInt (fun j => z j * (C.K t).Q a.castSucc (C.col l j))
  have hlin : sumFinInt (fun j => z j *
      sumFinInt (fun a => w a * (C.K t).Q a.castSucc (C.col l j))) =
      sumFinInt (fun a => w a * f a) := by
    simp only [f, ← sumFinInt_mul_left]
    rw [sumFinInt_swap]
    exact sumFinInt_congr fun _ => sumFinInt_congr fun _ => Int.mul_left_comm _ _ _
  simp only [Int.mul_add, sumFinInt_add, sumFinInt_mul_right] at hd
  rw [hlin] at hd
  have hz' : (3 : Int) ∣ sumFinInt z * c := Int.dvd_mul_of_dvd_left hz
  have hf : (3 : Int) ∣ sumFinInt (fun a => w a * (f a - 1)) :=
    sum_dvd fun a => Int.dvd_mul_of_dvd_right (he a)
  simp only [Int.mul_sub, Int.mul_one, sumFinInt_sub] at hf
  omega

private theorem combine_slices (M : Fin r → IntVec N) (v : IntVec (r*26)) (j : Fin N)
    (f : IntVec 26) :
    sumFinInt (fun a => linCombInt (slice v a) M j * f a) =
      linCombInt (fun i => sumFinInt (fun a => slice v a i * f a)) M j := by
  simp only [linCombInt, ← sumFinInt_mul_right]
  rw [sumFinInt_swap]
  exact sumFinInt_congr fun _ => sumFinInt_congr fun _ => by ac_rfl

namespace FourBases

variable {D : OuterDesign 27 u N} {I : RowSelection N r} (B : FourBases D I)
    (C : CoreCertificate)

theorem independent (B : FourBases D I) : D.IndexedIndependent I 3 :=
  RowKernel.of_columns (B.cols 0) (B.basis 0)

/-- Use the field assigned to a column by the old bases. -/
noncomputable def cores (j : Fin N) : SkewCore 27 := by
  classical
  exact if h : ∃ t i, B.cols t i = j then C.K (Classical.choose h) else C.K 0

theorem cores_cols (t : Fin 4) (i : Fin r) : B.cores C (B.cols t i) = C.K t := by
  have h : ∃ s j, B.cols s j = B.cols t i := ⟨t, i, rfl⟩
  rw [cores, dif_pos h]
  obtain ⟨j, hj⟩ := Classical.choose_spec h
  rw [(B.inj _ j _ i hj).1]

def nextCols (l : Fin 4) (x : Fin (r*26)) : Fin (N*27) :=
  pairIndex (B.cols (C.which l (innerIndex x)) (outerIndex x)) (C.col l (innerIndex x))

theorem nextCols_pair (l : Fin 4) (i : Fin r) (j : Fin 26) :
    B.nextCols C l (pairIndex i j) = pairIndex (B.cols (C.which l j) i) (C.col l j) := by
  simp [nextCols]

theorem nextCols_inj (l : Fin 4) (x : Fin (r*26)) (m : Fin 4) (y : Fin (r*26))
    (h : B.nextCols C l x = B.nextCols C m y) : l = m ∧ x = y := by
  obtain ⟨ho, hi⟩ := pairIndex_inj.mp h
  obtain ⟨hw, he⟩ := B.inj _ _ _ _ ho
  obtain ⟨hl, hj⟩ := C.inj _ _ _ _ hw hi
  refine ⟨hl, ?_⟩
  have e : pairIndex (outerIndex x) (innerIndex x) = pairIndex (outerIndex y) (innerIndex y) :=
    pairIndex_inj.mpr ⟨he, hj⟩
  simpa only [pairIndex_outer_inner] using e

private theorem next_basis (l : Fin 4) :
    RowKernel 3 (fun i j => (D.growCol (B.cores C)).Y
      ((I.prod (RowSelection.dropLast 26)).rows i) (B.nextCols C l j)) := by
  intro v hv
  let X := fun i => D.X (I.rows i)
  let Y := fun i => D.Y (I.rows i)
  let w (j : Fin N) (a : Fin 26) := linCombInt (slice v a) Y j
  have hcol (k : Fin 26) (t : Fin 4) (ht : C.which l k = t) (b : Fin r) :
      (3 : Int) ∣ linCombInt (sliceSum v) X (B.cols t b) +
        sumFinInt (fun a => w (B.cols t b) a * (C.K t).Q a.castSucc (C.col l k)) := by
    have h := hv (pairIndex b k)
    change (3 : Int) ∣ linCombInt v (fun i => (D.growCol (B.cores C)).Y
      ((I.prod (RowSelection.dropLast 26)).rows i)) (B.nextCols C l (pairIndex b k)) at h
    rw [B.nextCols_pair, D.growCol_restricted, ht, B.cores_cols] at h
    exact h
  obtain ⟨t, ht⟩ := C.remove_constant l
  have hsum : ∀ i, (3 : Int) ∣ sliceSum v i := by
    apply B.basis t (sliceSum v)
    intro b
    have hw := ht (linCombInt (sliceSum v) X (B.cols t b)) (w (B.cols t b))
      (fun j hj => hcol j t hj b)
    have he := combine_slices Y v (B.cols t b) (ones 26)
    simp only [ones, Int.mul_one] at he
    exact he ▸ hw
  have hx (j : Fin N) : (3 : Int) ∣ linCombInt (sliceSum v) X j :=
    sum_dvd fun i => Int.dvd_mul_of_dvd_left (hsum i)
  have hc (k : Fin 26) : ∀ i, (3 : Int) ∣
      sumFinInt (fun a => slice v a i * (C.K (C.which l k)).Q a.castSucc (C.col l k)) := by
    apply B.basis (C.which l k) _
    intro b
    let j := B.cols (C.which l k) b
    have hd := Int.dvd_sub (hcol k _ rfl b) (hx j)
    change (3 : Int) ∣ linCombInt (sliceSum v) X j + _ - linCombInt (sliceSum v) X j at hd
    rw [show ∀ x y : Int, x + y - x = y from fun x y => by omega] at hd
    have he := combine_slices Y v j (fun a => (C.K (C.which l k)).Q a.castSucc (C.col l k))
    exact he ▸ hd
  intro x
  cases x using pairIndex_cases with
  | pair i a =>
    exact C.basis l (fun b => slice v b i) (fun k => hc k i) a

/-- Each new line contains exactly `26r` columns and has trivial left kernel. -/
noncomputable def grow : FourBases (D.growCol (B.cores C)) (I.prod (RowSelection.dropLast 26)) where
  cols := B.nextCols C
  inj := B.nextCols_inj C
  basis := B.next_basis C

end FourBases
end FJ.Combinatorics.PartialHadamards
