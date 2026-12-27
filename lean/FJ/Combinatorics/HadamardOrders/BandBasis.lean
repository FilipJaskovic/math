import FJ.Combinatorics.HadamardOrders.BandMasks

/-! The three-bit change of basis selects a single signed block. -/
namespace Skew.Band
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def parity (n : Nat) : Int := if n % 2 = 0 then 1 else -1

def upper (i : Eight) := i.val / 4
def mid (i : Eight) := i.val / 2 % 2
def low (i : Eight) := i.val % 2
def phase (i : Eight) := mid i * low i + upper i * mid i

def F : Mat Eight := ⟨fun i j => parity
  (upper i * upper j + mid i * mid j + low i * low j + phase i + phase j)⟩

theorem F_signs : Sign8 F := by decide +kernel
theorem F_symm : Fᵀ = F := Mat.ext (show Eq8 Fᵀ F by decide +kernel)
theorem F_norm : Norm F 8 := by
  have sq : F * F = 8 •ₘ 1 := Mat.ext (show Eq8 (F * F) (8 •ₘ 1) by decide +kernel)
  constructor <;> rw [F_symm, sq]

def unitBlock (a b : Nat) : Mat Eight :=
  ⟨fun i j => if upper i = a ∧ upper j = b
    then parity (mid i * mid j + low i * low j) else 0⟩

def rowBit (i j : Eight) := (mid i + low j) % 2
def wt (i j : Eight) := parity (phase i + phase j + low i * low j +
  rowBit i j * upper i + rowBit j i * upper j)

abbrev contracted (a b : Nat) := ∀ i j : Eight,
    (F * unitBlock a b * F) i j =
      if rowBit i j = a ∧ rowBit j i = b then 8 * wt i j else 0

theorem basis00 : contracted 0 0 := by decide +kernel
theorem basis01 : contracted 0 1 := by decide +kernel
theorem basis10 : contracted 1 0 := by decide +kernel
theorem basis11 : contracted 1 1 := by decide +kernel

/-- Each of the four blocks carries the same order-four Walsh matrix. -/
def padded (t : Nat → Nat → Int) : Mat Eight :=
  t 0 0 •ₘ unitBlock 0 0 + t 0 1 •ₘ unitBlock 0 1 +
  t 1 0 •ₘ unitBlock 1 0 + t 1 1 •ₘ unitBlock 1 1

theorem padded_at (t : Nat → Nat → Int) (i j : Eight) :
    padded t i j = t (upper i) (upper j) * parity (mid i * mid j + low i * low j) := by
  have hi : upper i = 0 ∨ upper i = 1 := by unfold upper; omega
  have hj : upper j = 0 ∨ upper j = 1 := by unfold upper; omega
  rcases hi with hi|hi <;> rcases hj with hj|hj <;> simp [padded,unitBlock,hi,hj]

theorem signed_block (t : Nat → Nat → Int) (i j : Eight) :
    (Fᵀ * padded t * F) i j = 8 * wt i j * t (rowBit i j) (rowBit j i) := by
  have hi : rowBit i j = 0 ∨ rowBit i j = 1 := by unfold rowBit; omega
  have hj : rowBit j i = 0 ∨ rowBit j i = 1 := by unfold rowBit; omega
  simp only [F_symm,padded,mul_add,add_mul,mul_scale,scale_mul]
  change t 0 0 * (F * unitBlock 0 0 * F) i j + t 0 1 * (F * unitBlock 0 1 * F) i j +
    t 1 0 * (F * unitBlock 1 0 * F) i j + t 1 1 * (F * unitBlock 1 1 * F) i j = _
  rw [basis00,basis01,basis10,basis11]
  rcases hi with hi|hi <;> rcases hj with hj|hj <;> simp [hi,hj,Int.mul_comm]

end Skew.Band
