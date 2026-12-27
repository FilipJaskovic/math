import FJ.Combinatorics.HadamardOrders.BandWindows

/-! The two lengths f,g alternate around the four squares. Offset 0
or 2 puts the column segment in a slot of the same parity, and
offset 1 in the other parity. Offset 3 is disjoint and either bound
works there. In the proof we drop the upper bound when offset = 3. -/
namespace Skew.Band.Uneven
set_option maxHeartbeats 1500000
/-- The window in the tile of period f+g+t, before the reversal. -/
def hole (f g t x y : Int) : Prop :=
  (x ≤ y ∧ y < x+t) ∨ (x ≤ y+(f+g+t) ∧ y+(f+g+t) < x+t)

def firstActive (f g t r c : Int) (row col : Bool) (offset : Nat) : Prop :=
  firstSquare t c col offset ∧
  ¬hole f g t (if row then f+t+r else r)
    (if offset = 0 then (if col then f+t+c else t+c) else c)

def secondActive (f g t r c : Int) (row col : Bool) (offset : Nat) : Prop :=
  secondSquare t r c row col offset ∧
  ¬hole f g t (g+r)
    (if offset = 1 then (if col then g+t+c else t+c) else c)

/-- First residual band uses increasing indices with interval [r-t,r).
The other one uses decreasing indices with interval [r,r+t). -/
def gap (g t r c : Int) (row col : Bool) (offset : Nat) : Prop :=
  row = col ∧
  if row then
    (offset = 0 ∧ r ≤ c ∧ c < r+t) ∨ (offset = 1 ∧ g+c < r+t)
  else
    (offset = 0 ∧ r-t ≤ c ∧ c < r) ∨ (offset = 1 ∧ g+r-t ≤ c)

theorem alternating_squares (f g t r c : Int) (hf : t < f) (hg : t < g)
    (row col : Bool) (offset : Nat)
    (hr : 0 ≤ r ∧ r < (if row then g else f))
    (hc : 0 ≤ c ∧ (offset ≠ 3 → c < (if offset = 1 then (if col then f else g)
                        else (if col then g else f)))) :
    let a := firstActive f g t r c row col offset
    let b := secondActive f g t r c row col offset
    let g := gap g t r c row col offset
    ((firstSquare t c col offset ∨ secondSquare t r c row col offset) ↔
      (a ∨ b ∨ g)) ∧ ¬(a ∧ b) ∧ ¬(a ∧ g) ∧ ¬(b ∧ g) := by
  dsimp only [firstActive,secondActive,hole,firstSquare,secondSquare,gap]
  cases row <;> cases col <;> by_cases h0 : offset = 0 <;>
    by_cases h1 : offset = 1 <;> simp [h0,h1] at hr hc ⊢ <;> omega



end Skew.Band.Uneven
