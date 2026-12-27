import FJ.Combinatorics.PartialHadamards.PaleyBasic
import FJ.Combinatorics.PartialHadamards.DesignCore
import FJ.Lattices.LongShadows.ModelCertificate

/-!
# Matrix certificates at width 28

The first check identifies the Paley table using the nonzero squares
of the ternary cubic field. The others certify both Gram matrices and
all 28 characteristic columns of the replacement.
-/

namespace FJ.Combinatorics.PartialHadamards.Paley

open FJ.Lattices.LongShadows

/-- Coefficients in the order `a + b z + c z²`. -/
def ternary (i : Fin 27) : Int × Int × Int :=
  (i.val / 9, (i.val / 3) % 3, i.val % 3)

/-- Square in the quotient by `z³ - z + 1`. -/
def square27 (i : Fin 27) : Int × Int × Int :=
  let (a,b,c) := ternary i
  ((a*a - 2*b*c) % 3, (2*a*b + 2*b*c - c*c) % 3, (b*b + 2*a*c + c*c) % 3)

def difference27 (x y : Fin 27) : Int × Int × Int :=
  let (a,b,c) := ternary x
  let (d,e,f) := ternary y
  ((a-d) % 3, (b-e) % 3, (c-f) % 3)

theorem paley_criterion : ∀ x y : Fin 27, H₀ x.succ y.succ = 1 ↔
    ∃ i : Fin 27, i ≠ 0 ∧ square27 i = difference27 x y := by
  decide +kernel

theorem H₀_first_row : H₀ 0 = ones 28 := by
  funext j
  exact (show ∀ j, H₀ 0 j = 1 by decide +kernel) j

theorem H₀_first_col : ∀ i, H₀ i 0 = 1 := by decide +kernel

theorem H₀_sign : ∀ i, IsSign (H₀ i) := by
  unfold IsSign
  decide +kernel

theorem H₀_normalized (i : Fin 28) : Normalized (H₀ i) := by
  intro j hj
  rw [show j = 0 from Fin.ext hj]
  exact H₀_first_col i

theorem H₀_gram : ∀ i j, dotI (H₀ i) (H₀ j) = if i = j then 28 else 0 := by
  decide +kernel

theorem H₀_columns : ∀ i j, dotI (fun k => H₀ k i) (fun k => H₀ k j) =
    if i = j then 28 else 0 := by
  decide +kernel

/-- The order-27 skew core used also in the outer construction. -/
def core : SkewCore 27 where
  Q i j := if i = j then 0 else -H₀ i.succ j.succ
  skew := by decide +kernel
  offDiag := by decide +kernel
  rowSum := by decide +kernel
  gram := by decide +kernel

theorem H₀_core : ∀ i j : Fin 27, H₀ i.succ j.succ =
    -(core.Q i j + if i = j then 1 else 0) := by
  decide +kernel

theorem A_first : A 0 = ones 28 := H₀_first_row

theorem A_sign (i : Fin 5) : IsSign (A i) := H₀_sign _

theorem A_normalized (i : Fin 5) : Normalized (A i) := H₀_normalized _

theorem A_gram (i j : Fin 5) : dotI (A i) (A j) = if i = j then 28 else 0 := by
  simp [A, H₀_gram, Fin.ext_iff]

theorem F_gram (i j : Fin 23) : dotI (F i) (F j) = if i = j then 28 else 0 := by
  simp [F, H₀_gram, Fin.ext_iff]

theorem M_gram : ∀ i j, dotI (M i) (M j) = if i = j then 28 else 0 := by
  decide +kernel

theorem M_columns : ∀ i j, dotI (fun k => M k i) (fun k => M k j) =
    if i = j then 28 else 0 := by
  decide +kernel

theorem R_gram (i j : Fin 23) : dotI (R i) (R j) = if i = j then 28 else 0 := by
  rw [← M_last i, ← M_last j, M_gram]
  simp [Fin.ext_iff]

theorem R_A (i : Fin 23) (j : Fin 5) : dotI (R i) (A j) = 0 := by
  rw [← M_last, ← M_first, M_gram]
  simp only [Fin.ext_iff]
  split <;> omega

theorem replacement_gram : ∀ i j, dotI (fun k => R k i) (fun k => R k j) =
    dotI (fun k => F k i) (fun k => F k j) := by
  intro i j
  have he := (M_columns i j).trans (H₀_columns i j).symm
  unfold dotI at he
  rw [IntLattice.sumFinInt_split (m₁ := 5) (m₂ := 23),
    IntLattice.sumFinInt_split (m₁ := 5) (m₂ := 23) (fun k => H₀ k i * H₀ k j)] at he
  simp only [M_first, M_last] at he
  exact Int.add_left_cancel he

open IntLattice.Model

/-- The doubled-coordinate test verifies that each replacement column
is in the characteristic class `W + 2O`. -/
theorem R_block : ∀ j, Block (subInt (fun i => R i j) W) := by
  simp only [block_test]
  decide +kernel

end FJ.Combinatorics.PartialHadamards.Paley
