import FJ.Combinatorics.HadamardOrders.Algebra

/-! The eight masks for symmetric insertion. The four coordinates
of a row or column are read from its most significant bit down. -/
namespace Skew.Colour

def bit (x : F) (i : Nat) : Bool := ((x.val >>> i) % 2 == 1)

def pm (x : Bool) : Int := if x then -1 else 1

theorem pm_sign (x : Bool) : Sign (pm x) := by cases x <;> decide

def D : Mat F := ⟨fun x y =>
  pm ((if bit x 3 == bit y 3 then bit x 3 else bit x 2 ^^ bit y 2) ^^
    (x.val % 4 == y.val % 4))⟩

abbrev Key := Bool × Bool × Bool

def key (x y : F) : Key :=
  if bit x 3 then (true, !(bit y 0 ^^ bit x 1), bit y 1)
  else (false, bit x 1, !(bit x 0 ^^ bit y 1))

def entry (x y : F) : Int :=
  if bit x 3 then pm (!(bit x 2 ^^ (bit y 0 && !bit x 0)))
  else pm (bit x 2 ^^ bit y 3 ^^ (bit x 0 && !bit y 0))

def mask (t i j : Bool) : Mat F :=
  ⟨fun x y => if (t,i,j) = key x y then entry x y else 0⟩

theorem signed (x y : F) : Sign (entry x y) := by
  unfold entry; split <;> exact pm_sign _

def left (t i k : Bool) := mask t i false * (mask t k false)ᵀ
def right (t j l : Bool) := (mask t false j)ᵀ * mask t false l

set_option maxRecDepth 10000
set_option maxHeartbeats 60000000

theorem symmetric : Dᵀ = D := by apply matrix_check; decide +kernel
theorem square : D * D = 16 •ₘ 1 := by apply matrix_check; decide +kernel

theorem exchange (t i j : Bool) : D * mask t i j = -(mask (!t) i j * D) := by
  cases t <;> cases i <;> cases j <;> apply matrix_check <;> decide +kernel

theorem nil (t i j u k l : Bool) : mask t i j * mask u k l = 0 := by
  cases t <;> cases i <;> cases j <;> cases u <;> cases k <;> cases l <;>
    apply matrix_check <;> decide +kernel

theorem rows (t i j u k l : Bool) :
    mask t i j * (mask u k l)ᵀ = if t = u ∧ j = l then left t i k else 0 := by
  cases t <;> cases i <;> cases j <;> cases u <;> cases k <;> cases l <;>
    apply matrix_check <;> decide +kernel

theorem cols (t i j u k l : Bool) :
    (mask t i j)ᵀ * mask u k l = if t = u ∧ i = k then right t j l else 0 := by
  cases t <;> cases i <;> cases j <;> cases u <;> cases k <;> cases l <;>
    apply matrix_check <;> decide +kernel

def mass (t : Bool) := left t false false + left t true true +
    (right t false false + right t true true)

theorem partition : mass false + mass true = 16 •ₘ (1 : Mat F) := by
  apply matrix_check; decide +kernel

end Skew.Colour
