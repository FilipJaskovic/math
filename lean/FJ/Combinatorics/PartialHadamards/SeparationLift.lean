import FJ.Combinatorics.PartialHadamards.SeparationRank
import FJ.Combinatorics.PartialHadamards.OuterIsometry
import FJ.Combinatorics.PartialHadamards.RecognizeBasic
import FJ.Combinatorics.PartialHadamards.SignsRows

/-!
# Integral coordinates for a perpendicular sign

We write c times the sign as an orthogonal sum with integer local
coordinates. All finite half-differences have integral numerators,
because local lattice vectors have constant parity. This convention
works with the universal denominator Nq and with smaller multiples
arising from a change of code.
-/

namespace FJ.Combinatorics.PartialHadamards

open FJ.Lattices.LongShadows

variable {p q u N c : Nat} {D : OuterDesign q u N} {δ x : IntVec (N*q)}
  {B : Fin N → ModCode p (q+1)}

/-- There is no nonzero vector perpendicular to a complete set of rows. -/
theorem ModCode.IsCode.zero_of_complete {n : Nat} {E : ModCode p n} (hE : E.IsCode)
    (hw : n = 4*p) (hp : 3 ≤ p) (hodd : p%2 = 1) (ht : E.t = n)
    {z : IntVec n} (ho : ∀ y, IsRow E y → dotI z y = 0) : z = zeroInt n := by
  change (rows E).length = n at ht
  let b := fun i : Fin n => (rows E)[i.val]'(by omega)
  have hm : ∀ i, b i ∈ rows E := fun _ => List.getElem_mem _
  have hn : ∀ i j : Fin n, i.val < j.val → b i ≠ b j :=
    fun i j h => List.pairwise_iff_getElem.mp (rows_nodup E) _ _ _ _ h
  apply orthogonal_basis_zero (IntLattice.stdLattice n) b
  · intro a ha
    funext j
    have hh := congrArg (fun v => dotI v (b j)) ha
    change dotI (linCombInt a b) (b j) = dotI (zeroInt n) (b j) at hh
    rw [dotI_linComb_left, dotI_zero_left] at hh
    have he : sumFinInt (fun i => a i * dotI (b i) (b j)) = a j * n := by
      apply Eq.trans _ (sumFinInt_single j (fun i => a i * n))
      apply sumFinInt_congr
      intro i
      by_cases h : i = j
      · rw [if_pos h, h, (mem_rows.mp (hm j)).1.2.1.dot_self]
      have hne : b i ≠ b j := by
        rcases show i.val < j.val ∨ j.val < i.val by omega with h' | h'
        · exact hn i j h'
        · exact Ne.symm (hn j i h')
      rw [if_neg h, hE.rows_orth hw hp hodd (hm i) (hm j) hne, Int.mul_zero]
    rw [he] at hh
    exact (Int.mul_eq_zero.mp hh).resolve_right (by omega)
  · intro i
    rw [← dotI_std]
    exact ho _ (mem_rows.mp (hm i)).1

namespace OuterDesign

/-- Integral numerators for a sign perpendicular to the counted global
rows. The hypotheses on local pairings are derived from those rows. -/
structure Lift (D : OuterDesign q u N) (δ : IntVec (N*q))
    (B : Fin N → ModCode p (q+1)) (x : IntVec (N*q)) (c : Nat) where
  hB : D.Valid δ B
  hx : IsSign x
  hc : 0 < c
  f : Fin N → IntVec (q+1)
  mem : ∀ i, (B i).K (f i)
  eq : D.combine δ f = smulInt (c : Int) x
  orth : ∀ i y, IsRow (B i) y → dotI (f i) y = 0

namespace Lift

variable (R : D.Lift δ B x c)

theorem sum (i : Fin N) : sumFinInt (R.f i) = 0 := (R.mem i).2.1

theorem parity (i : Fin N) : ConstParity (R.f i) := (R.mem i).2.2

theorem support {P : Fin N → Prop} (hcomp : ∀ i, ¬ P i → (B i).t = q+1)
    (i : Fin N) (hi : ¬ P i) : R.f i = zeroInt _ :=
  (R.hB.localCode i).zero_of_complete R.hB.sizes.width R.hB.sizes.p_ge
    R.hB.sizes.p_odd (hcomp i hi) (R.orth i)

/-- Infinity coordinates and negated finite coordinates, scaled by c. -/
def gamma : IntVec N := fun i => R.f i 0

def g (z : Fin q) : IntVec N := fun i => -R.f i z.succ

def slice (_R : D.Lift δ B x c) (z : Fin q) : IntVec N :=
  fun j => flipColumns δ x (pairIndex j z)

theorem slice_sign (z : Fin q) : IsSign (R.slice z) :=
  fun j => R.hB.sign.flipColumns R.hx (pairIndex j z)

theorem gamma_sum (i : Fin N) : R.gamma i = sumFinInt (fun z => R.g z i) := by
  have h := R.sum i
  rw [sumFinInt_succ] at h
  unfold g gamma
  rw [sumFinInt_neg]
  omega

/-- The slice equation with the common change of column signs undone. -/
theorem coordinates (z : Fin q) :
    addInt (linCombInt R.gamma D.X) (linCombInt (R.g z) D.Y) = smulInt c (R.slice z) := by
  funext j
  have he := congrFun R.eq (pairIndex j z)
  simp only [combine, D.embed_coord, sumFinInt_mul_left, smulInt] at he
  have hh : sumFinInt (fun i => D.X i j * R.f i 0 - D.Y i j * R.f i z.succ) =
      c * R.slice z j := by
    unfold slice flipColumns
    rcases R.hB.sign (pairIndex j z) with h | h <;> rw [h] at he ⊢ <;> grind
  unfold addInt linCombInt smulInt
  rw [← hh, ← sumFinInt_add]
  apply sumFinInt_congr
  intro i
  unfold g gamma
  grind

/-- The numerator of a half-difference. -/
def half (z z' : Fin q) : IntVec N :=
  fun i => (R.g z i - R.g z' i) / 2

def delta (z z' : Fin q) : IntVec N :=
  fun j => (R.slice z j - R.slice z' j) / 2

theorem half_eq (z z' : Fin q) (i : Fin N) :
    2 * R.half z z' i = R.g z i - R.g z' i := by
  have := R.parity i z.succ z'.succ
  unfold half g
  omega

theorem delta_eq (z z' : Fin q) (j : Fin N) :
    2 * R.delta z z' j = R.slice z j - R.slice z' j := by
  have := R.slice_sign z j
  have := R.slice_sign z' j
  unfold delta
  omega

theorem delta_ternary (z z' : Fin q) (j : Fin N) :
    R.delta z z' j = 0 ∨ R.delta z z' j = 1 ∨ R.delta z z' j = -1 := by
  have := R.slice_sign z j
  have := R.slice_sign z' j
  unfold delta
  omega

theorem transform_half (z z' : Fin q) :
    linCombInt (R.half z z') D.Y = smulInt c (R.delta z z') := by
  funext j
  have h := congrFun (R.coordinates z) j
  have h' := congrFun (R.coordinates z') j
  unfold addInt smulInt at h h'
  apply Int.eq_of_mul_eq_mul_left (by decide : (2 : Int) ≠ 0)
  change smulInt 2 (linCombInt (R.half z z') D.Y) j = _
  rw [← Separation.scale_comb, show smulInt 2 (R.half z z') =
    subInt (R.g z) (R.g z') from funext (R.half_eq z z')]
  have he : linCombInt (subInt (R.g z) (R.g z')) D.Y j =
      linCombInt (R.g z) D.Y j - linCombInt (R.g z') D.Y j := by
    simp only [linCombInt, subInt, Int.sub_mul, sumFinInt_sub]
  rw [he, smulInt, Int.mul_left_comm, R.delta_eq]
  grind

theorem energy :
    sumFinInt (fun i => dotI (R.f i) (R.f i)) = c * (c * ((q+1 : Nat) : Int)) := by
  have h := D.dot_combine R.hB.sign R.sum R.sum
  rw [R.eq, dotI_smul_left, dotI_smul_right, R.hx.dot_self, R.hB.sizes.size_int] at h
  apply Int.eq_of_mul_eq_mul_left (by have := R.hB.sizes.b_pos; omega :
    ((q*u : Nat) : Int) ≠ 0)
  rw [← h]
  ac_rfl

end Lift
end OuterDesign
end FJ.Combinatorics.PartialHadamards
