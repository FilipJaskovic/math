import FJ.Combinatorics.PartialHadamards.OuterIsometry
import FJ.Combinatorics.PartialHadamards.RecognizeBasic

/-!
# Components in the outer sum

The adjoint of each local map gives the component after subtracting its
mean. We keep the numerator with common denominator `N*q`, so the formulas
hold on every ambient integer vector, even outside the image lattice.
-/
namespace FJ.Combinatorics.PartialHadamards.OuterDesign

open FJ.Lattices.LongShadows

variable {p q u N : Nat} (D : OuterDesign q u N) {δ : IntVec (N*q)}

theorem embed_linComb (δ : IntVec (N*q)) (i : Fin N) {k : Nat}
    (c : IntVec k) (v : Fin k → IntVec (q+1)) :
    D.embed δ i (linCombInt c v) = linCombInt c (fun j => D.embed δ i (v j)) := by
  funext r
  simp only [embed, flipColumns, phi, linCombInt]
  rw [← sumFinInt_mul_left, ← sumFinInt_mul_left, ← sumFinInt_sub, ← sumFinInt_mul_left]
  apply sumFinInt_congr
  intro j
  grind

/-- Adjoint in the unscaled coordinates. -/
def adjoint (δ x : IntVec (N*q)) (i : Fin N) : IntVec (q+1) :=
  fun j => dotI x (D.embed δ i (unitInt j))

theorem dot_adjoint (δ x : IntVec (N*q)) (i : Fin N) (f : IntVec (q+1)) :
    dotI (D.adjoint δ x i) f = dotI x (D.embed δ i f) := by
  rw [dotI_comm]
  change sumFinInt (fun j => f j * dotI x (D.embed δ i (unitInt j))) = _
  rw [← dotI_linComb_right x f (fun j => D.embed δ i (unitInt j)),
    ← D.embed_linComb, IntLattice.linCombInt_basis]

/-- Numerator of the local projection, with denominator the target width. -/
def component (δ x : IntVec (N*q)) (i : Fin N) : IntVec (q+1) :=
  subInt (smulInt ((q+1 : Nat) : Int) (D.adjoint δ x i))
    (smulInt (sumFinInt (D.adjoint δ x i)) (ones _))

theorem component_sum (δ x : IntVec (N*q)) (i : Fin N) :
    sumFinInt (D.component δ x i) = 0 := by
  unfold component subInt smulInt
  rw [sumFinInt_sub, sumFinInt_mul_left, sumFinInt_mul_left, sum_ones, Int.mul_comm, Int.sub_self]

theorem dot_component (δ x : IntVec (N*q)) (i : Fin N)
    {f : IntVec (q+1)} (hf : sumFinInt f = 0) :
    dotI (D.component δ x i) f = ((q+1 : Nat) : Int) * dotI x (D.embed δ i f) := by
  rw [component, dotI_sub_left, dotI_smul_left, dotI_smul_left, dotI_ones_left, hf,
    Int.mul_zero, Int.sub_zero, D.dot_adjoint]

private def basisVector (z : Fin q) : IntVec (q+1) :=
  subInt (unitInt z.succ) (unitInt 0)

private def dualVector (z : Fin q) : IntVec (q+1) :=
  subInt (smulInt ((q+1 : Nat) : Int) (unitInt z.succ)) (ones _)

private theorem basis_sum (z : Fin q) : sumFinInt (basisVector z) = 0 := by
  unfold basisVector subInt
  rw [sumFinInt_sub, sum_unit, sum_unit, Int.sub_self]

private theorem dual_sum (z : Fin q) : sumFinInt (dualVector z) = 0 := by
  unfold dualVector subInt smulInt
  rw [sumFinInt_sub, sumFinInt_mul_left, sum_unit, Int.mul_one, sum_ones, Int.sub_self]

private theorem basis_dot (z t : Fin q) :
    dotI (basisVector z) (dualVector t) = if z = t then ((q+1 : Nat) : Int) else 0 := by
  rw [dualVector, dotI_sub_right, dotI_ones_right, basis_sum, Int.sub_zero,
    dotI_smul_right, dotI_unit_right]
  have ht : t.succ ≠ 0 := by intro he; have := congrArg Fin.val he; simp at this
  by_cases h : z = t <;> simp [basisVector, subInt, unitInt, h, Ne.symm, ht]

private def basis (δ : IntVec (N*q)) (k : Fin (N*q)) :=
  D.embed δ (outerIndex k) (basisVector (innerIndex k))

private def dualBasis (δ : IntVec (N*q)) (k : Fin (N*q)) :=
  D.embed δ (outerIndex k) (dualVector (innerIndex k))

private theorem basis_pair (h : OuterParameters p q u N) (hs : IsSign δ)
    (k l : Fin (N*q)) :
    dotI (D.basis δ k) (D.dualBasis δ l) = if k = l then ((N*q : Nat) : Int) else 0 := by
  rw [basis, dualBasis, D.dot_embed hs _ _ (basis_sum _) (dual_sum _), basis_dot]
  by_cases h₁ : outerIndex k = outerIndex l
  · rw [if_pos h₁]
    by_cases h₂ : innerIndex k = innerIndex l
    · have hkl : k = l := by
        rw [← pairIndex_outer_inner k, h₁, h₂, pairIndex_outer_inner]
      rw [if_pos h₂, if_pos hkl, h.size_int, Int.mul_comm]
    · rw [if_neg h₂, if_neg (fun e => h₂ (congrArg innerIndex e)), Int.mul_zero]
  · rw [if_neg h₁, if_neg (fun e => h₁ (congrArg outerIndex e))]

private theorem basis_independent (h : OuterParameters p q u N) (hs : IsSign δ)
    (c : IntVec (N*q)) (hc : linCombInt c (D.basis δ) = zeroInt _) :
    c = zeroInt _ := by
  funext k
  have he := congrArg (fun x => dotI x (D.dualBasis δ k)) hc
  change dotI (linCombInt c (D.basis δ)) _ = dotI (zeroInt _) _ at he
  rw [dotI_linComb_left, dotI_zero_left] at he
  have hg : sumFinInt (fun j => c j * dotI (D.basis δ j) (D.dualBasis δ k)) =
      c k * ((N*q : Nat) : Int) := by
    refine Eq.trans ?_ (sumFinInt_single k (fun j => c j * ((N*q : Nat) : Int)))
    apply sumFinInt_congr
    intro j
    rw [D.basis_pair h hs]
    split <;> simp
  rw [hg] at he
  exact (Int.mul_eq_zero.mp he).resolve_right (by have := h.n_pos; omega)

/-- The full-rank assertion for the orthogonal sum. -/
theorem eq_of_embed_dot (h : OuterParameters p q u N) (hs : IsSign δ) {x y : IntVec (N*q)}
    (he : ∀ i f, sumFinInt f = 0 → dotI x (D.embed δ i f) = dotI y (D.embed δ i f)) :
    x = y := by
  have hz : subInt x y = zeroInt _ := by
    apply orthogonal_basis_zero (IntLattice.stdLattice _) (D.basis δ) (D.basis_independent h hs)
    intro k
    rw [← dotI_std, dotI_sub_left, basis, he _ _ (basis_sum _), Int.sub_self]
  funext k
  have : x k - y k = 0 := congrFun hz k
  omega

/-- The projections recover the vector, after clearing the common denominator. -/
theorem combine_component (h : OuterParameters p q u N) (hs : IsSign δ) (x : IntVec (N*q)) :
    D.combine δ (D.component δ x) = smulInt ((N*q : Nat) : Int) x := by
  apply D.eq_of_embed_dot h hs
  intro i f hf
  rw [D.dot_combine_embed hs i (D.component_sum δ x) hf, D.dot_component δ x i hf,
    dotI_smul_left, h.size_int]
  grind

end FJ.Combinatorics.PartialHadamards.OuterDesign
