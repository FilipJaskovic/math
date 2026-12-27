import FJ.Combinatorics.HadamardOrders.Conference

/-! A projective rotation, including its wrap at the end of a period. -/
namespace Skew.Quartic
open Band Poly Block
set_option maxHeartbeats 60000000
set_option maxRecDepth 10000

def wrapPhase (s w : Bool) : Phase := if w then 0 - jump s else 0

def stepBlock (s w : Bool) : Mat Colour :=
  ⟨fun x y =>
    if (if s then high x ≠ high y else high x = high y) ∧ mid x = mid y ∧ low x = low y
    then realAt ((if s then high x else 1) + (wrapPhase s w).val + part y + 3*part x)
    else 0⟩

theorem plain : ∀ s, eq16 (stepBlock s false) (U s) := by decide +kernel

theorem unit_step : ∀ s w, eq16 (stepBlock s w * (stepBlock s w)ᵀ) 1 := by decide +kernel

theorem step_perm : ∀ s w (x : Colour), ∃ y : Colour,
    ∀ z, On (y = z) (stepBlock s w x z) := by
  unfold On Sign
  decide +kernel

theorem stepD : ∀ s w, eq16 (stepBlock s w * D) (D * stepBlock s w) := by decide +kernel

def advance (s w v : Bool) (a : Phase) := a + jump s + wrapPhase s w + wrapPhase s v

theorem stepG : ∀ s w v a, eq16 (stepBlock s w * G a)
    (G (advance s w v a) * stepBlock s v) := by decide +kernel

end Skew.Quartic
