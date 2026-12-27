import FJ.Combinatorics.MaximalDeterminants.Finite

/-!
Sharp product bound for two opposite moments on a finite cube. The proof
is by conditioning on one bit at a time; it needs no transcendental functions.
-/

namespace FJ.MaxDet

theorem pow_sum (r : Rat) (m n : Nat) : r^(m+n) = r^m * r^n := by
  induction n with
  | zero => simp [Rat.pow_zero]
  | succ n ih => rw [Nat.add_succ,Rat.pow_succ,ih,Rat.pow_succ r n,Rat.mul_assoc]

theorem pow_times (r : Rat) (m n : Nat) : r^(m*n) = (r^m)^n := by
  induction n with
  | zero => simp [Rat.pow_zero]
  | succ n ih => rw [Nat.mul_succ,pow_sum,ih,Rat.pow_succ]

theorem pow_index {r : Rat} (h : 1 ≤ r) {m n : Nat} (l : m ≤ n) : r^m ≤ r^n := by
  induction n with
  | zero => rw [show m = 0 by omega]; exact Rat.le_refl
  | succ n ih =>
    by_cases b : m = n+1
    · rw [b]; exact Rat.le_refl
    have t := Rat.mul_le_mul_of_nonneg_left h (Rat.pow_nonneg (n := n) (show 0 ≤ r by grind))
    rw [Rat.mul_one] at t
    rw [Rat.pow_succ r n]
    exact Rat.le_trans (ih (by omega)) t

theorem pow_base {x y : Rat} (p : 0 ≤ x) (h : x ≤ y) (n : Nat) : x^n ≤ y^n := by
  induction n with
  | zero => rw [Rat.pow_zero,Rat.pow_zero]; exact Rat.le_refl
  | succ n ih =>
    rw [Rat.pow_succ,Rat.pow_succ]
    have t := Rat.mul_le_mul_of_nonneg_left h (Rat.pow_nonneg (n := n) p)
    exact Rat.le_trans t (Rat.mul_le_mul_of_nonneg_right ih (by grind))

abbrev Bits := List Bool

def cube : Nat → (Bits → Rat) → Rat
  | 0, f => f []
  | n+1, f => (cube n (fun x => f (false::x)) + cube n (fun x => f (true::x))) / 2

def reverseSigns (x : Bits) : Bits := x.map Bool.not

theorem cube_mono {n : Nat} {f g : Bits → Rat} (h : ∀ x, x.length = n → f x ≤ g x) :
    cube n f ≤ cube n g := by
  induction n generalizing f g with
  | zero => exact h [] rfl
  | succ n ih =>
    have u (a : Bool) := ih (f := fun x => f (a::x)) (g := fun x => g (a::x))
      (fun x hx => h _ (by simp [hx]))
    have v := u false
    have w := u true
    rw [cube,cube]; grind

theorem cube_const (n : Nat) (c : Rat) : cube n (fun _ => c) = c := by
  induction n <;> simp only [cube, *] <;> grind

theorem cube_congr {n : Nat} {f g : Bits → Rat} (h : ∀ x, x.length = n → f x = g x) :
    cube n f = cube n g := by
  exact Rat.le_antisymm (cube_mono fun x hx => by rw [h x hx]; exact Rat.le_refl)
    (cube_mono fun x hx => by rw [h x hx]; exact Rat.le_refl)

theorem cube_nonneg {n : Nat} {f : Bits → Rat} (h : ∀ x, x.length = n → 0 ≤ f x) :
    0 ≤ cube n f := by
  rw [← cube_const n 0]
  exact cube_mono h

theorem bits_scaled (n : Nat) (a : Rat) (f : Bits → Rat) :
    cube n (fun x => a * f x) = a * cube n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => rw [cube,cube,ih,ih]; grind

theorem cube_add (n : Nat) (f g : Bits → Rat) :
    cube n (fun x => f x + g x) = cube n f + cube n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => rw [cube,cube,cube,ih,ih]; grind

theorem cube_total {α : Type} (n : Nat) (I : List α) (f : Bits → α → Rat) :
    cube n (fun x => total I (f x)) = total I (fun i => cube n (fun x => f x i)) := by
  induction I with
  | nil => exact cube_const n 0
  | cons i I ih => simp only [total_cons,cube_add,ih]

theorem cube_reversal (n : Nat) (f : Bits → Rat) :
    cube n (fun x => f (reverseSigns x)) = cube n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [cube,cube]
    rw [show (fun x => f (reverseSigns (false::x))) = (fun x => f (true::reverseSigns x)) by rfl,
        show (fun x => f (reverseSigns (true::x))) = (fun x => f (false::reverseSigns x)) by rfl,
        ih (fun x => f (true::x)),ih (fun x => f (false::x)),Rat.add_comm]

/-- Every edge in direction i has oscillation at most the i-th entry of L. -/
def Oscillation : List Nat → (Bits → Nat) → Prop
  | [], _ => True
  | k::L, f =>
    (∀ a b : Bool, ∀ x : Bits, x.length = L.length → f (a::x) ≤ f (b::x) + k) ∧
    ∀ a : Bool, Oscillation L (fun x => f (a::x))

def momentFactor (q : Rat) := (q+1)*(q+1)/(4*q)

theorem split_moment {q a b c d M : Rat} (p : 0 < q)
    (ac : a*c ≤ M) (bd : b*d ≤ M) (ab : a ≤ q*b) (ba : b ≤ q*a)
    (cd : c ≤ q*d) (dc : d ≤ q*c) :
    (a+b)/2 * ((c+d)/2) ≤ momentFactor q * M := by
  have t := Rat.mul_nonneg (show 0 ≤ q*b-a by grind) (show 0 ≤ q*d-c by grind)
  have s := Rat.mul_nonneg (show 0 ≤ q*a-b by grind) (show 0 ≤ q*c-d by grind)
  have z : 2*q*((a+b)*(c+d)) ≤ (q+1)*(q+1)*(a*c+b*d) := by
    rw [show (q+1)*(q+1)*(a*c+b*d) =
      2*q*((a+b)*(c+d)) + (q*b-a)*(q*d-c) + (q*a-b)*(q*c-d) by grind]
    grind
  have e := Rat.le_trans z (Rat.mul_le_mul_of_nonneg_left (show a*c+b*d ≤ 2*M by grind)
    (sq_nonneg (q+1)))
  apply Rat.le_of_mul_le_mul_left _ (show 0 < 4*q by grind)
  rw [momentFactor,← Rat.mul_assoc _ _ M,show 4*q * ((q+1)*(q+1)/(4*q)) = (q+1)*(q+1)
    by rw [Rat.mul_comm,Rat.div_mul_cancel (by grind)]]
  rw [show (q+1)*(q+1)*(2*M) = 2*((q+1)*(q+1)*M) by grind] at e
  rw [show 4*q*((a+b)/2*((c+d)/2)) = (2*q*((a+b)*(c+d)))/2 by grind]
  grind

end FJ.MaxDet
