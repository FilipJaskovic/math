import FJ.Combinatorics.PartialHadamards.CodeTypeBasic
import FJ.Combinatorics.PartialHadamards.SignsRows

/-!
# The code dictionary at arbitrary modulus

A sign belongs to the code construction when the indicator of its negative
coordinates lies in the code. This formulation retains the information lost
by reducing the sign itself modulo an even modulus.
-/

namespace FJ.Combinatorics.PartialHadamards

open FJ.Lattices.LongShadows Classical

variable {m n : Nat} {E : ModCode m n} {x : IntVec n}

/-- Indicator of the negative coordinates of a sign. -/
def halfMinus (x : IntVec n) : IntVec n := fun i => (1 - x i) / 2

theorem IsSign.twice_halfMinus (hx : IsSign x) :
    smulInt 2 (halfMinus x) = subInt (ones n) x := by
  funext i
  have := hx i
  simp only [smulInt, halfMinus, subInt, ones]
  omega

theorem IsSign.halfMinus_neg (hx : IsSign x) :
    halfMinus (negInt x) = subInt (ones n) (halfMinus x) := by
  funext i
  have := hx i
  simp only [halfMinus, negInt, subInt, ones]
  omega

theorem IsSign.halfMinus_sum (hx : IsSign x) :
    2 * sumFinInt (halfMinus x) = (n : Int) - sumFinInt x := by
  have h := congrArg sumFinInt hx.twice_halfMinus
  unfold smulInt subInt at h
  rwa [sumFinInt_mul_left, sumFinInt_sub, sum_ones] at h

def IsAdmissibleRow (E : ModCode m n) (x : IntVec n) : Prop :=
  halfMinus x ∈ E ∧ IsSign x ∧ (sumFinInt x = 0 ∨ x = ones n ∨ x = negInt (ones n))

noncomputable def rowsAdmissible (E : ModCode m n) : List (IntVec n) :=
  (intBox n 1).filter fun x => decide (IsAdmissibleRow E x ∧ Normalized x)

theorem mem_rowsAdmissible :
    x ∈ rowsAdmissible E ↔ IsAdmissibleRow E x ∧ Normalized x := by
  simp only [rowsAdmissible, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨mem_intBox (fun i => by have := h.1.2.1 i; omega), h⟩⟩

theorem rowsAdmissible_nodup (E : ModCode m n) :
    (rowsAdmissible E).Nodup := (intBox_nodup n 1).filter _

theorem IsAdmissibleRow.neg (hx : IsAdmissibleRow E x) (hone : ones n ∈ E) :
    IsAdmissibleRow E (negInt x) := by
  refine ⟨by rw [hx.2.1.halfMinus_neg]; exact E.sub_mem hone hx.1, hx.2.1.neg, ?_⟩
  rcases hx.2.2 with he | rfl | rfl
  · exact Or.inl (by unfold negInt; rw [sumFinInt_neg, he]; rfl)
  · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inl (by funext i; simp [negInt]))

theorem IsAdmissibleRow.orient_mem (hx : IsAdmissibleRow E x) (hone : ones n ∈ E) :
    orient x ∈ rowsAdmissible E := by
  unfold orient
  split
  · exact mem_rowsAdmissible.mpr ⟨hx, by assumption⟩
  · exact mem_rowsAdmissible.mpr
      ⟨hx.neg hone, hx.2.1.normalized_or_neg.resolve_left (by assumption)⟩

namespace ModCode

theorem ones_mem_rowsAdmissible (E : ModCode m n) : ones n ∈ rowsAdmissible E :=
  mem_rowsAdmissible.mpr
    ⟨⟨E.zero_mem, fun _ => Or.inl rfl, Or.inr (Or.inl rfl)⟩, fun _ _ => rfl⟩

noncomputable def tA (E : ModCode m n) : Nat := (rowsAdmissible E).length

noncomputable def rA (E : ModCode m n) : Nat := n - E.tA

/-- The sublattice of lifts whose coordinate sum vanishes modulo `2m`. -/
def DA (E : ModCode m n) (x : IntVec n) : Prop :=
  x ∈ E ∧ (2 * (m : Int)) ∣ sumFinInt x

/-- The other coset, containing the vectors `m eᵢ`. -/
def IsLiftA (E : ModCode m n) (x : IntVec n) : Prop :=
  x ∈ E ∧ (2 * (m : Int)) ∣ sumFinInt x - m

private def LiftNormA (E : ModCode m n) (k : Nat) : Prop :=
  ∃ x, E.IsLiftA x ∧ dotI x x = (k : Int)

noncomputable def muA (E : ModCode m n) : Nat :=
  if h : ∃ k, E.LiftNormA k then choose (exists_min_nat E.LiftNormA h) else 0

noncomputable def dA (E : ModCode m n) : Nat := (m*m - E.muA) / (2*m)

/-- The scaled lattice before choosing a basis, with pairing divided by `n`. -/
def LA (E : ModCode m n) (x : IntVec n) : Prop :=
  ∃ c : Int, ∃ a : IntVec n, E.DA a ∧ x = addInt (smulInt c (ones n)) (smulInt 2 a)

def KA (E : ModCode m n) (x : IntVec n) : Prop := E.LA x ∧ sumFinInt x = 0

/-- The norm condition needed for the parity of the scaled lattice. -/
def NormOnD (E : ModCode m n) : Prop := ∀ ⦃x⦄, E.DA x → (2 * (m : Int)) ∣ dotI x x

theorem IsAdmissible.normOnD (hE : E.IsAdmissible) : E.NormOnD := by
  intro x hx
  by_cases he : m%2 = 0
  · exact hE.even he hx.1
  obtain ⟨k, hk⟩ := hE.code.orth hx.1 hx.1
  obtain ⟨l, hl⟩ := hx.2
  have h := dotI_self_mod_two x
  rw [hk, odd_mul_mod_two (by omega), hl, Int.mul_assoc] at h
  refine ⟨k/2, ?_⟩
  rw [hk, Int.mul_comm 2, Int.mul_assoc, show 2 * (k/2) = k by omega]

theorem basis_isLiftA (E : ModCode m n) (i : Fin n) : E.IsLiftA (smulInt m (unitInt i)) := by
  refine ⟨E.multiple_mem _, ?_⟩
  unfold smulInt
  rw [sumFinInt_mul_left, sum_unit, Int.mul_one, Int.sub_self]
  exact Int.dvd_zero _

theorem square_isLiftA (E : ModCode m n) (hn : n = 4*m) (hm : 0 < m) :
    ∃ x, E.IsLiftA x ∧ dotI x x = ((m*m : Nat) : Int) := by
  let i : Fin n := ⟨0, by omega⟩
  refine ⟨_, E.basis_isLiftA i, ?_⟩
  rw [dotI_smul_left, dotI_smul_right, dotI_unit_left]
  simp [unitInt]

theorem muA_spec (E : ModCode m n) (hn : n = 4*m) (hm : 0 < m) :
    (∃ x, E.IsLiftA x ∧ dotI x x = (E.muA : Int)) ∧
      ∀ x, E.IsLiftA x → (E.muA : Int) ≤ dotI x x := by
  have h : ∃ k, E.LiftNormA k := ⟨_, E.square_isLiftA hn hm⟩
  have hmin := choose_spec (exists_min_nat E.LiftNormA h)
  unfold muA
  rw [dif_pos h]
  refine ⟨hmin.1, fun x hx => ?_⟩
  have hnneg : 0 ≤ dotI x x := by rw [dotI_std]; exact (IntLattice.stdLattice n).normI_nonneg x
  have hval := Int.toNat_of_nonneg hnneg
  have hge := Nat.le_of_not_gt fun hlt => hmin.2 (dotI x x).toNat hlt ⟨x, hx, hval.symm⟩
  omega

end ModCode
end FJ.Combinatorics.PartialHadamards
