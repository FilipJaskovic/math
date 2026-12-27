import FJ.Combinatorics.MaximalDeterminants.BandOrder
import FJ.Combinatorics.MaximalDeterminants.Cube

/-! Exact normalized values, including the case of changes in a common row or column. -/

namespace FJ.MaxDet.Band

variable {α β : Type} {I : List α} {J : List β} {H R : Matrix α β}
  {n x : Rat}

def AtValue (I : List α) (J : List β) (H : Matrix α β) (x : Rat) :=
  det (normalizedGram J H) I = x*x

theorem Shape.fourth (g : Shape I J H n) : 4*((J.length/4 : Nat) : Rat) = n := by
  have t := g.four
  rw [← g.size,show (4 : Rat) = ((4 : Nat) : Rat) by rfl,← Rat.natCast_mul,show 4*(J.length/4) = J.length by omega]

theorem Shape.ordering (g : Shape I J H n) :
    0 < endpoint n ∧ endpoint n < matchingValue n (J.length/4) ∧
    matchingValue n (J.length/4) < minorPair n ∧ minorPair n < lone n ∧ lone n < 1 :=
  band_order g.large g.fourth

variable [DecidableEq α]

theorem relative_value (g : Shape I J H n) (h : Hadamard I J R)
    (v : minor H I J = minor R I J * x) : AtValue I J H x := by
  have t := h.2.det_sq g.rows g.cols g.equal
  have p := Rat.ne_of_gt (Rat.natCast_pos.mpr g.width_pos)
  have f : ((J.length : Rat)⁻¹)^I.length * (J.length : Rat)^I.length = 1 := by
    rw [← power_product,Rat.inv_mul_cancel _ p]; exact (Sign.even_pow (.inl rfl) (by have := g.four; have := g.equal; omega))
  rw [AtValue,normalized_det g.cols g.equal,v,show minor R I J*x*(minor R I J*x) =
    (minor R I J * minor R I J)*(x*x) by grind,t,← Rat.mul_assoc,f,Rat.one_mul]

variable [DecidableEq β]

theorem WithinTwo.value (w : WithinTwo I J H) (g : Shape I J H n) :
    AtValue I J H 1 ∨ AtValue I J H (lone n) ∨ AtValue I J H (minorPair n) ∨
    AtValue I J H (endpoint n) := by
  cases w with
  | exactH h => exact .inl (relative_value g h (by rw [Rat.mul_one]))
  | one hi hj h =>
    have t := h.flip_one g.rows g.cols g.equal hi hj
    rw [flip_cancel,g.size] at t
    exact .inr (.inl (relative_value g h t))
  | two hi hk hj hl ne h =>
    rename_i i k j l
    have t := h.flip_two g.rows g.cols g.equal hk hi hl hj (by grind)
    rw [flip_cancel,flip_cancel,g.size] at t
    have s := (((h.1 k hk l hl).mul (h.1 i hi j hj)).mul (h.1 i hi l hl)).mul (h.1 k hk j hj)
    right; right
    rcases s with s|s
    · right; apply relative_value g h; rw [t,s,endpoint]; grind
    left; apply relative_value g h; rw [t,s,minorPair]; grind

end FJ.MaxDet.Band
