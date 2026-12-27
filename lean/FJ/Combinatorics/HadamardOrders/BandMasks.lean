import FJ.Combinatorics.HadamardOrders.BandNorm

/-! A symmetric completion using two compatible inputs and an explicit
pair of complementary masks. All finite checks use the kernel. -/
namespace Skew.Band
open LocalFrames
set_option linter.unusedSectionVars false

abbrev Eight := Fin 8

def tab (m : List (List Int)) : Mat Eight :=
  ⟨fun i j => ((m[i.val]?.getD [])[j.val]?).getD 0⟩

def P : Mat Eight := tab [
  [ 1, 1, 1, 1, 1, 1, 1, 1],
  [ 1,-1, 1,-1, 1,-1, 1,-1],
  [ 1, 1,-1,-1, 1, 1,-1,-1],
  [ 1,-1,-1, 1, 1,-1,-1, 1],
  [ 1, 1, 1, 1,-1,-1,-1,-1],
  [ 1,-1, 1,-1,-1, 1,-1, 1],
  [ 1, 1,-1,-1,-1,-1, 1, 1],
  [ 1,-1,-1, 1,-1, 1, 1,-1]]

def Q : Mat Eight := tab [
  [ 1, 1, 1,-1, 1, 1,-1, 1],
  [ 1, 1, 1,-1,-1,-1, 1,-1],
  [ 1, 1,-1, 1, 1, 1, 1,-1],
  [-1,-1, 1,-1, 1, 1, 1,-1],
  [ 1,-1, 1, 1, 1,-1,-1,-1],
  [ 1,-1, 1, 1,-1, 1, 1, 1],
  [-1, 1, 1, 1,-1, 1,-1,-1],
  [ 1,-1,-1,-1,-1, 1,-1,-1]]

def X : Mat Eight := tab [
  [ 1, 1, 0, 1, 1, 1, 0, 1],
  [ 0,-1, 0, 0, 0,-1, 0, 0],
  [ 0, 1, 0, 0, 0, 1, 0, 0],
  [-1, 1, 0,-1,-1, 1, 0,-1],
  [ 0, 1, 1, 1, 0,-1,-1,-1],
  [ 0, 0, 0,-1, 0, 0, 0, 1],
  [ 0, 0, 0, 1, 0, 0, 0,-1],
  [ 0,-1,-1, 1, 0, 1, 1,-1]]

def Y : Mat Eight := tab [
  [ 0, 0, 1, 0, 0, 0, 1, 0],
  [ 1, 0, 1,-1, 1, 0, 1,-1],
  [ 1, 0,-1,-1, 1, 0,-1,-1],
  [ 0, 0, 1, 0, 0, 0, 1, 0],
  [ 1, 0, 0, 0,-1, 0, 0, 0],
  [ 1,-1, 1, 0,-1, 1,-1, 0],
  [-1,-1, 1, 0, 1, 1,-1, 0],
  [ 1, 0, 0, 0,-1, 0, 0, 0]]

abbrev Eq8 (a b : Mat Eight) := ∀ i j : Eight, a i j = b i j
abbrev Sign8 (a : Mat Eight) := ∀ i j : Eight, a i j = 1 ∨ a i j = -1
abbrev disj := ∀ i j : Eight,
    ((X i j = 1 ∨ X i j = -1) ∧ Y i j = 0) ∨
    ((Y i j = 1 ∨ Y i j = -1) ∧ X i j = 0)

set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

theorem signsP : Sign8 P := by decide +kernel
theorem signsQ : Sign8 Q := by decide +kernel
theorem masks : disj := by decide +kernel
theorem transposeP : Pᵀ = P := Mat.ext (show Eq8 Pᵀ P by decide +kernel)
theorem transposeQ : Qᵀ = Q := Mat.ext (show Eq8 Qᵀ Q by decide +kernel)
theorem normP : Norm P 8 := by
  have e : P * P = 8 •ₘ 1 := Mat.ext (show Eq8 (P * P) (8 •ₘ 1) by decide +kernel)
  constructor <;> rw [transposeP,e]
theorem normQ : Norm Q 8 := by
  have e : Q * Q = 8 •ₘ 1 := Mat.ext (show Eq8 (Q * Q) (8 •ₘ 1) by decide +kernel)
  constructor <;> rw [transposeQ,e]
theorem rows0 : X * Yᵀ = 0 := Mat.ext (show Eq8 (X * Yᵀ) 0 by decide +kernel)
theorem cols0 : Xᵀ * Y = 0 := Mat.ext (show Eq8 (Xᵀ * Y) 0 by decide +kernel)
theorem rows8 : X * Xᵀ + Y * Yᵀ = 8 •ₘ 1 :=
  Mat.ext (show Eq8 (X * Xᵀ + Y * Yᵀ) (8 •ₘ 1) by decide +kernel)
theorem cols8 : Xᵀ * X + Yᵀ * Y = 8 •ₘ 1 :=
  Mat.ext (show Eq8 (Xᵀ * X + Yᵀ * Y) (8 •ₘ 1) by decide +kernel)
theorem routeX : P * X = Y * Q := Mat.ext (show Eq8 (P * X) (Y * Q) by decide +kernel)
theorem routeY : P * Y = X * Q := Mat.ext (show Eq8 (P * Y) (X * Q) by decide +kernel)

end Skew.Band
