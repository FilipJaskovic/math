import FJ.Combinatorics.PartialHadamards.SlicesCut
import FJ.Combinatorics.PartialHadamards.SeparationSingle

/-!
# The common local sign

A factorization of the finite coordinates by signs determines the
coordinate at infinity. When the sum of those signs is one, the full
local components are scalar multiples of one sign.
-/
namespace FJ.Combinatorics.PartialHadamards.Slices

open FJ.Lattices.LongShadows

variable {N u c : Nat} {D : OuterDesign 27 u N} {δ x : IntVec (N*27)}
  {B : Fin N → ModCode 7 28} {R : D.Lift δ B x c} {P : Fin N → Prop}

/-- Conclusion of the two-value lemma. The integer vector `w`
represents the numerator of the common vector with denominator `c`. -/
structure Factor (R : D.Lift δ B x c) (P : Fin N → Prop) where
  w : IntVec N
  supp : Supported P w
  nonzero : ∃ i, w i ≠ 0
  ε : IntVec 27
  sign : IsSign ε
  r : Nat
  pos : 0 < r
  odd : r%2 = 1
  lt : r < 27
  dvd : r ∣ 27*u
  sum : sumFinInt ε = r
  values : ∀ z, R.g z = smulInt (ε z) w
  comp : ∀ j, Complement c (r * linCombInt w D.X j) (linCombInt w D.Y j)

namespace Factor

variable (F : Factor R P)

theorem gamma : R.gamma = smulInt F.r F.w := by
  funext i
  simp only [R.gamma_sum, F.values, smulInt, sumFinInt_mul_right, F.sum]

theorem integral (i : Fin N) : (c : Int) ∣ ((27*u : Nat) : Int) * F.w i :=
  integral_of_ternary (fun j => (F.comp j).right) i

theorem admissible (hr : F.r = 1) : Admissible D c F.w := by
  intro j
  simpa only [hr, Int.natCast_one, Int.one_mul] using F.comp j

theorem factors (hr : F.r = 1) :
    ∃ f, IsSign f ∧ ∀ i, R.f i = smulInt (F.w i) f := by
  let f : IntVec 28 := Fin.cases 1 (fun z => -F.ε z)
  refine ⟨f, ?_, ?_⟩
  · intro j
    cases j using Fin.cases with
    | zero => exact Or.inl rfl
    | succ z =>
      change -F.ε z = 1 ∨ -F.ε z = -1
      have := F.sign z
      omega
  · intro i
    funext j
    cases j using Fin.cases with
    | zero =>
      change R.gamma i = F.w i * 1
      rw [F.gamma, hr, smulInt, Int.natCast_one, Int.one_mul, Int.mul_one]
    | succ z =>
      have he := congrFun (F.values z) i
      change -R.f i z.succ = F.ε z * F.w i at he
      change R.f i z.succ = F.w i * -F.ε z
      grind

/-- The factor sign is orthogonal to each row retained at all
the possibly active positions. -/
theorem common_sign (hr : F.r = 1) :
    ∃ f, IsSign f ∧ (∀ i, R.f i = smulInt (F.w i) f) ∧
      ∀ y, (∀ i, P i → IsRow (B i) y) → dotI f y = 0 := by
  obtain ⟨f, hf, he⟩ := F.factors hr
  obtain ⟨i, hi⟩ := F.nonzero
  refine ⟨f, hf, he, ?_⟩
  intro y hy
  have ho := R.orth i y (hy i (Classical.byContradiction fun h => hi (F.supp i h)))
  rw [he, dotI_smul_left] at ho
  exact (Int.mul_eq_zero.mp ho).resolve_left hi

theorem local_of_support (hr : F.r = 1) (i : Fin N) (hs : ∀ j, j ≠ i → F.w j = 0) :
    D.Local δ B x := by
  obtain ⟨f, _, he⟩ := F.factors hr
  apply R.local_of_single i
  intro j hj
  rw [he, hs j hj]
  funext k
  exact Int.zero_mul _

end Factor
end FJ.Combinatorics.PartialHadamards.Slices
