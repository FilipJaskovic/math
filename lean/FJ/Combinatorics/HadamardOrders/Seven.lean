import Std

/-! The integer certificate for the seven prime directions. We keep
M_i multiplied by 8191 and L_y by 8192, so that no divisibility
assumptions on m,t₁,t₂ are needed for the balance identities. -/
namespace Skew.Seven
set_option maxHeartbeats 2000000

inductive Case where
  | q29 | q41 | q89 | q101

def prime : Case → Int
  | .q29 => 29
  | .q41 => 41
  | .q89 => 89
  | .q101 => 101

def exponent : Case → Nat
  | .q29 => 20
  | .q41 => 21
  | .q89 => 24
  | .q101 => 24

structure Row where
  y : Int
  s : Int
  u : Int

def table : Case → List Row
  | .q29 => [⟨1,64,12043⟩, ⟨2,5597,10187⟩, ⟨4,12717,1⟩, ⟨5,1,1⟩, ⟨16,1,920⟩]
  | .q41 => [⟨1,6,1439⟩, ⟨2,7361,31277⟩, ⟨4,22563,1⟩, ⟨5,1,1⟩, ⟨16,1,1442⟩]
  | .q89 => [⟨1,35004,89427⟩, ⟨2,125909,73571⟩, ⟨4,1,28⟩, ⟨5,1,1⟩, ⟨16,1,1725⟩]
  | .q101 => [⟨1,16896,81541⟩, ⟨2,126425,55367⟩, ⟨4,1,13⟩, ⟨5,1,8191⟩, ⟨16,1,1112⟩]

def first (c : Case) (r : Row) := prime c + 7*r.y

def tally (c : Case) (f : Row → Int) : Int := ((table c).map f).sum

def weight (c : Case) (v : Row → Int) := tally c (fun r => r.s * v r)
def moment (c : Case) (v w : Row → Int) := tally c (fun r => (r.u-r.s) * v r * w r)

theorem entries (c : Case) :
    let x := first c
    let y := Row.y
    (table c).map y = [1,2,4,5,16] ∧
    (table c).all (fun r => decide (0 < r.u ∧ r.u < 8192*r.s ∧ 2+x r+y r ≤ 231 ∧
      x r < 4*8191*weight c x ∧ y r < 4*8191*weight c y)) = true ∧
    moment c x x = weight c x ∧ moment c x y = 0 ∧ moment c y y = weight c y ∧
    weight c (fun r => 1+x r+y r) = 2^exponent c := by
  cases c <;> decide +kernel

/-- 8192 times the number of source positions before division into parts. -/
def source (c : Case) (m t₁ t₂ : Int) (r : Row) :=
  let T := first c r * t₁ + r.y * t₂
  4*((8192*r.s-r.u)*(m+T) + r.u*(m-8191*T))

def demand (c : Case) (v : Row → Int) (m t : Int) := 4 * weight c v * (m-t)

theorem balance (c : Case) (m t₁ t₂ : Int) :
    let x := first c
    let y := Row.y
    tally c (fun r => x r * source c m t₁ t₂ r) = 8192*demand c x m t₁ ∧
    tally c (fun r => y r * source c m t₁ t₂ r) = 8192*demand c y m t₂ ∧
    tally c (fun r => 4*r.s*(m+x r*t₁+y r*t₂)) + demand c x m t₁ + demand c y m t₂ =
      2^(exponent c+2)*m := by
  cases c <;> simp only [tally,table,source,demand,weight,first,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,prime,exponent] <;> grind

/-- Trial division for the only large exceptional characteristic. -/
theorem trial : ∀ i : Fin 91, 2 ≤ i.val → 8191 % i.val ≠ 0 := by decide +kernel

theorem irreducible (u v : Nat) (hu : 2 ≤ u) (hv : 2 ≤ v) : u*v ≠ 8191 := by
  intro eq
  have large (a b : Nat) (h : 2 ≤ a) (e : a*b = 8191) : 91 ≤ a := by
    apply Nat.le_of_not_gt
    intro h'
    have g := trial ⟨a,h'⟩ h
    change 8191 % a ≠ 0 at g
    apply g
    rw [← e, Nat.mul_mod_right]
  have low := Nat.mul_le_mul (large u v hu eq) (large v u hv ((Nat.mul_comm v u).trans eq))
  omega

end Skew.Seven
