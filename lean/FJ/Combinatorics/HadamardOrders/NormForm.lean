import FJ.Combinatorics.HadamardOrders.QuadraticField
/-! Multiplicative norm, determinants, and the absence of zero divisors. -/
namespace Skew.Singer.Ext
open Lean.Grind Index
set_option linter.unusedSectionVars false

variable {F : Type} [CommRing F] {c : F}

def conj (x : Ext c) : Ext c := ⟨x.re,-x.im⟩
def norm (x : Ext c) : F := x.re*x.re - c*x.im*x.im
def det (x y : Ext c) : F := x.re*y.im - x.im*y.re

@[simp] theorem conj_re (x : Ext c) : (conj x).re = x.re := rfl
@[simp] theorem conj_im (x : Ext c) : (conj x).im = -x.im := rfl
@[simp] theorem base_zero : base (c:=c) 0 = 0 := rfl
@[simp] theorem base_one : base (c:=c) 1 = 1 := rfl

theorem base_inj {x y : F} (h : base (c:=c) x = base y) : x = y := congrArg re h
theorem base_ne {x : F} (h : x ≠ 0) : base (c:=c) x ≠ 0 := fun e => h (base_inj e)

theorem base_mul (x y : F) : base (c:=c) (x*y) = base x * base y := by
  apply ext <;> simp <;> grind
theorem base_add (x y : F) : base (c:=c) (x+y) = base x + base y := by
  apply ext <;> simp <;> grind
theorem base_pow (x : F) (m : Nat) : base (c:=c) (x ^ m) = (base x) ^ m := by
  induction m with
  | zero => rw [Semiring.pow_zero, Semiring.pow_zero, base_one]
  | succ n ih => rw [Semiring.pow_succ, Semiring.pow_succ, base_mul, ih]

theorem norm_mul (x y : Ext c) : norm (x*y) = norm x * norm y := by
  simp only [norm,mul_re,mul_im]; grind

theorem norm_base (x : Ext c) : base (norm x) = x * conj x := by
  apply ext <;> simp [norm] <;> grind

theorem det_self (x : Ext c) : det x x = 0 := by unfold det; grind
theorem det_swap (x y : Ext c) : det y x = -det x y := by unfold det; grind
theorem det_conj (x y : Ext c) : det (conj x) (conj y) = -det x y := by
  simp only [det,conj_re,conj_im]; grind
theorem det_mul (u x y : Ext c) : det (u*x) (u*y) = norm u * det x y := by
  simp only [det,norm,mul_re,mul_im]; grind

theorem det_left (r : F) (x y : Ext c) : det (base r * x) y = r * det x y := by
  simp only [det,mul_re,mul_im,base_re,base_im]; grind
theorem det_right (r : F) (x y : Ext c) : det x (base r * y) = r * det x y := by
  simp only [det,mul_re,mul_im,base_re,base_im]; grind
theorem det_add (x y z : Ext c) : det x (y+z) = det x y + det x z := by
  simp only [det,add_re,add_im]; grind

variable [Domain F] [Index F] [NonSquare c]

theorem norm_ne {x : Ext c} (h : x ≠ 0) : norm x ≠ 0 := by
  intro e; unfold norm at e
  by_cases y : x.im = 0
  · have u : x.re ≠ 0 := fun r => h (ext r y)
    exact Domain.prod u u (by grind)
  obtain ⟨z,f⟩ := inv_exists y
  apply NonSquare.ne (x:=c) (x.re*z)
  calc
    _ = (x.re*x.re) * (z*z) := by grind
    _ = c * (x.im*z) * (x.im*z) := by grind
    _ = _ := by rw [f]; grind

instance : Domain (Ext c) where
  nz := base_ne Domain.nz
  prod := by
    intro x y h k e
    apply Domain.prod (norm_ne h) (norm_ne k)
    rw [← norm_mul,e]; simp only [norm,zero_re,zero_im]; grind

end Skew.Singer.Ext
