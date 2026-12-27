import FJ.Combinatorics.HadamardOrders.QuarticGram

/-! Real coordinates for the small complex matrices in the two
conference operators. Each index consists of three complex bits
followed by a real/imaginary bit. The phase convention is i^a. -/
namespace Skew.Quartic
open Band
set_option maxRecDepth 10000
set_option maxHeartbeats 32000000

abbrev Colour := Fin 16
abbrev Phase := Fin 4

def high (x : Colour) := x.val / 8
def mid (x : Colour) := x.val / 4 % 2
def low (x : Colour) := x.val / 2 % 2
def part (x : Colour) := x.val % 2

/-- Real part of (1+i)i^a, respectively of i^a. -/
def signAt (a : Nat) : Int := if (a+1) % 4 < 2 then 1 else -1
def realAt (a : Nat) : Int := if a%4 = 0 then 1 else if a%4 = 2 then -1 else 0

def base (x y : Colour) :=
  2*((high x + high y)*(mid x + mid y) + low x*low y)

def D : Mat Colour := ⟨fun x y => signAt
  (base x y + high x * (1-high y) + 2*(low x + low y) + part y + 3*part x)⟩

def G (a : Phase) : Mat Colour := ⟨fun x y => signAt
  (a.val + base x y + high x * high y + 3*(part x + part y))⟩

def partnerG (a : Phase) : Mat Colour := ⟨fun x y => signAt
  (a.val + base x y + high x * high y + 3*(part x + part y) +
    if high x = high y then 1 else 0)⟩

def root (a : Phase) : Mat Colour := ⟨fun x y =>
  if x.val / 2 = y.val / 2 then realAt (a.val + part y + 3*part x) else 0⟩

def U (s : Bool) : Mat Colour := if s then ⟨fun x y =>
  if high x ≠ high y ∧ mid x = mid y ∧ low x = low y
  then realAt (high x + part y + 3*part x) else 0⟩ else root 1

def jump (s : Bool) : Phase := if s then 1 else 2

abbrev eq16 (a b : Mat Colour) := ∀ i j, a i j = b i j
abbrev full16 (a : Mat Colour) := ∀ i j, a i j = 1 ∨ a i j = -1

theorem signsD : full16 D := by decide +kernel
theorem fullG : ∀ a, full16 (G a) := by decide +kernel
theorem fullPartner : ∀ a, full16 (partnerG a) := by decide +kernel

theorem symG : ∀ a, eq16 (G a)ᵀ (G a) := by decide +kernel
theorem symPartner : ∀ a, eq16 (partnerG a)ᵀ (partnerG a) := by decide +kernel
theorem add_two : ∀ a, eq16 (G (a+2)) (-(G a)) := by decide +kernel

theorem normD : Norm D 16 := norm (Mat.ext (show eq16 (D * Dᵀ) (16 •ₘ 1) by decide +kernel))
theorem gramG : ∀ a b, eq16 (G a * (G b)ᵀ) (16 •ₘ root (a-b)) := by decide +kernel

theorem opposeD : ∀ a, eq16 (D * G a) (-(G a * Dᵀ)) := by decide +kernel
theorem changeD : ∀ a, eq16 (G a * D) (D * partnerG a) := by decide +kernel

theorem normU : ∀ s, eq16 (U s * (U s)ᵀ) 1 := by decide +kernel
theorem moveD : ∀ s, eq16 (U s * D) (D * U s) := by decide +kernel
theorem moveG : ∀ s a, eq16 (U s * G a) (G (a + jump s) * U s) := by decide +kernel

end Skew.Quartic
