import Std

/-! Exact interval checks in the four-square construction. A row is in
(U_i, X_i) or Y_i, a column in Z_j or (V_{j+1}, W_j). Each such list
has length f. The offset is i-j modulo four, with values 0,...,3. -/
namespace Skew.Band

/-- Only squares i and i-1 can contain the indicated row. -/
def firstSquare (t c : Int) (col : Bool) (offset : Nat) : Prop :=
  offset = 0 ∨ (col = true ∧ offset = 1 ∧ c < t)

def secondSquare (t r c : Int) (row col : Bool) (offset : Nat) : Prop :=
  row = false ∧ r < t ∧ (offset = 1 ∨ (col = true ∧ offset = 2 ∧ c < t))

/-- The window in the tile of period 2f+t, before the reversal. -/
def hole (f t x y : Int) : Prop :=
  (x ≤ y ∧ y < x+t) ∨ (x ≤ y+(2*f+t) ∧ y+(2*f+t) < x+t)

def firstActive (f t r c : Int) (row col : Bool) (offset : Nat) : Prop :=
  firstSquare t c col offset ∧
  ¬hole f t (if row then f+t+r else r)
    (if offset = 0 then (if col then f+t+c else t+c) else c)

def secondActive (f t r c : Int) (row col : Bool) (offset : Nat) : Prop :=
  secondSquare t r c row col offset ∧
  ¬hole f t (f+r)
    (if offset = 1 then (if col then f+t+c else t+c) else c)

/-- First residual band uses increasing indices with interval [r-t,r).
The other one uses decreasing indices with interval [r,r+t). -/
def gap (f t r c : Int) (row col : Bool) (offset : Nat) : Prop :=
  row = col ∧
  if row then
    (offset = 0 ∧ r ≤ c ∧ c < r+t) ∨ (offset = 1 ∧ f+c < r+t)
  else
    (offset = 0 ∧ r-t ≤ c ∧ c < r) ∨ (offset = 1 ∧ f+r-t ≤ c)

theorem four_squares (f t r c : Int) (ht : 0 < t) (hf : t < f)
    (hr : 0 ≤ r ∧ r < f) (hc : 0 ≤ c ∧ c < f)
    (row col : Bool) (offset : Nat) :
    let a := firstActive f t r c row col offset
    let b := secondActive f t r c row col offset
    let g := gap f t r c row col offset
    ((firstSquare t c col offset ∨ secondSquare t r c row col offset) ↔
      (a ∨ b ∨ g)) ∧ ¬(a ∧ b) ∧ ¬(a ∧ g) ∧ ¬(b ∧ g) := by
  dsimp only [firstActive,secondActive,hole,firstSquare,secondSquare,gap]
  cases row <;> cases col <;> by_cases h0 : offset = 0 <;>
    by_cases h1 : offset = 1 <;> simp [h0,h1] <;> omega

/-- The source lengths in the first two rows and the last row of the table. -/
def massA (n t : Int) := 4*(n+t) + 22*(n-t)
def massB (n t : Int) := 64*(n+t) + 8*(n-t)

theorem window_balance (n x y : Int) :
    let t := 2*x+7*y
    let u := 7*x+2*y
    let v := 3*x+3*y
    2*massA n t + 7*massA n u + 3*massB n v = 450*(n-x) ∧
    7*massA n t + 2*massA n u + 3*massB n v = 450*(n-y) ∧
    26*(n+t) + 26*(n+u) + 72*(n+v) + 450*((n-x)+(n-y)) = 1024*n := by
  dsimp only [massA,massB]
  omega

end Skew.Band
