import FJ.Combinatorics.PartialHadamards.DesignCore

/-!
# Explicit skew cores

The prime-field cores use the quadratic character of the row index minus
the column index. At order 27 the sign is reversed. Each bit table of
nonzero squares is checked against the corresponding squaring formula,
and the core identities are checked on all rows.
-/
namespace FJ.Combinatorics.PartialHadamards

open FJ.Lattices.LongShadows

namespace PaleySeed

/-- Prime-field character table, with a bit set at each nonzero square. -/
def primeEntry {q : Nat} (mask : Nat) (i j : Fin q) : Int :=
  if i = j then 0 else if mask.testBit ((i.val + q - j.val) % q) then 1 else -1

theorem squares7 : ∀ i : Fin 7, Nat.testBit 0x16 i.val = true ↔
    ∃ x : Fin 7, x ≠ 0 ∧ x.val * x.val % 7 = i.val := by decide +kernel

theorem squares19 : ∀ i : Fin 19, Nat.testBit 0x30af2 i.val = true ↔
    ∃ x : Fin 19, x ≠ 0 ∧ x.val * x.val % 19 = i.val := by decide +kernel

/-- Subtraction in lexicographic coordinates `(a,b,c)` of `a+bz+cz²`. -/
def sub27 (x y : Fin 27) : Nat :=
  ((x.val / 9 + 3 - y.val / 9) % 3) * 9 +
  ((x.val / 3 % 3 + 3 - y.val / 3 % 3) % 3) * 3 +
  ((x.val % 3 + 3 - y.val % 3) % 3)

theorem sub27_lt (x y : Fin 27) : sub27 x y < 27 := by
  unfold sub27
  omega

/-- Reduce the square using `z³ = z−1` and `z⁴ = z²−z`. -/
def square27 (x : Fin 27) : Nat :=
  let a : Int := (x.val / 9 : Nat)
  let b : Int := (x.val / 3 % 3 : Nat)
  let c : Int := (x.val % 3 : Nat)
  9 * ((a*a - 2*b*c) % 3).toNat + 3 * ((2*a*b + 2*b*c - c*c) % 3).toNat +
    ((b*b + 2*a*c + c*c) % 3).toNat

theorem squares27 : ∀ i : Fin 27, Nat.testBit 0x11be2d2 i.val = true ↔
    ∃ x : Fin 27, x ≠ 0 ∧ square27 x = i.val := by decide +kernel

def entry27 (i j : Fin 27) : Int :=
  if i = j then 0 else if Nat.testBit 0x11be2d2 (sub27 i j) then -1 else 1

end PaleySeed

/-- The order-seven core for the Baumert–Hall substitution. -/
def core7 : SkewCore 7 where
  Q := PaleySeed.primeEntry 0x16
  skew := by decide +kernel
  offDiag := by decide +kernel
  rowSum := by decide +kernel
  gram := by decide +kernel

/-- The constant core for width 20. -/
def core19 : SkewCore 19 where
  Q := PaleySeed.primeEntry 0x30af2
  skew := by decide +kernel
  offDiag := by decide +kernel
  rowSum := by decide +kernel
  gram := by decide +kernel

/-- The Paley core used for the bordered order-28 starting pair. -/
def core27 : SkewCore 27 where
  Q := PaleySeed.entry27
  skew := by decide +kernel
  offDiag := by decide +kernel
  rowSum := by decide +kernel
  gram := by decide +kernel

end FJ.Combinatorics.PartialHadamards
