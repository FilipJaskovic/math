import FJ.Combinatorics.HadamardOrders.PrimeField
/-! The two-dimensional algebra F[t]/(t^2-c). -/
namespace Skew.Singer
open Lean.Grind Index
set_option linter.unusedSectionVars false

structure Ext {F : Type} (c : F) where
  re : F
  im : F

namespace Ext
variable {F : Type} {c : F}

@[ext] theorem ext {x y : Ext c} (r : x.re = y.re) (i : x.im = y.im) : x = y := by
  cases x; cases y; congr

def pack (t : F × F) : Ext c := ⟨t.1,t.2⟩

instance [Index F] : Index (Ext c) where
  elems := (elems (α:=F × F)).map pack
  nodup := distinct_image nodup (by
    intro i _ j _ e; cases i; cases j; simp [pack] at e; simp [e])
  mem x := List.mem_map.mpr ⟨(x.re,x.im), mem _, rfl⟩

@[simp] theorem card [Index F] : size (Ext c) = size F * size F := by
  change ((elems (α:=F × F)).map (pack (c:=c))).length = _
  rw [List.length_map]; exact size_prod

variable [CommRing F]

attribute [local instance] Semiring.natCast Ring.intCast

def base (x : F) : Ext c := ⟨x,0⟩
instance : Add (Ext c) := ⟨fun x y => ⟨x.re+y.re,x.im+y.im⟩⟩
instance : Neg (Ext c) := ⟨fun x => ⟨-x.re,-x.im⟩⟩
instance : Sub (Ext c) := ⟨fun x y => x + -y⟩
instance : Mul (Ext c) := ⟨fun x y =>
  ⟨x.re*y.re + c*x.im*y.im, x.re*y.im + x.im*y.re⟩⟩
instance : NatCast (Ext c) := ⟨fun n => base (n : F)⟩
instance : IntCast (Ext c) := ⟨fun n => base (n : F)⟩
instance (n : Nat) : OfNat (Ext c) n := ⟨base (OfNat.ofNat n : F)⟩
instance : SMul Nat (Ext c) := ⟨fun n x => (n : Ext c) * x⟩
instance : SMul Int (Ext c) := ⟨fun n x => (n : Ext c) * x⟩

def power (x : Ext c) : Nat → Ext c
  | 0 => 1
  | n+1 => power x n * x

instance : HPow (Ext c) Nat (Ext c) := ⟨power⟩

@[simp] theorem add_re (x y : Ext c) : (x+y).re = x.re+y.re := rfl
@[simp] theorem add_im (x y : Ext c) : (x+y).im = x.im+y.im := rfl
@[simp] theorem neg_re (x : Ext c) : (-x).re = -x.re := rfl
@[simp] theorem neg_im (x : Ext c) : (-x).im = -x.im := rfl
@[simp] theorem mul_re (x y : Ext c) : (x*y).re = x.re*y.re+c*x.im*y.im := rfl
@[simp] theorem mul_im (x y : Ext c) : (x*y).im = x.re*y.im+x.im*y.re := rfl
@[simp] theorem zero_re : (0 : Ext c).re = 0 := rfl
@[simp] theorem zero_im : (0 : Ext c).im = 0 := rfl
@[simp] theorem one_re : (1 : Ext c).re = 1 := rfl
@[simp] theorem one_im : (1 : Ext c).im = 0 := rfl
@[simp] theorem base_re (x : F) : (base (c:=c) x).re = x := rfl
@[simp] theorem base_im (x : F) : (base (c:=c) x).im = 0 := rfl

instance : CommRing (Ext c) where
  add_zero := by intros; apply ext <;> simp <;> grind
  add_comm := by intros; apply ext <;> simp <;> grind
  add_assoc := by intros; apply ext <;> simp <;> grind
  mul_assoc := by intros; apply ext <;> simp <;> grind
  mul_one := by intros; apply ext <;> simp <;> grind
  left_distrib := by intros; apply ext <;> simp <;> grind
  zero_mul := by intros; apply ext <;> simp <;> grind
  one_mul := by intros; apply ext <;> simp <;> grind
  mul_zero := by intros; apply ext <;> simp <;> grind
  right_distrib := by intros; apply ext <;> simp <;> grind
  pow_zero := by intros; rfl
  pow_succ := by intros; rfl
  ofNat_succ := by
    intro n; change base (c:=c) (OfNat.ofNat (n+1)) = base (OfNat.ofNat n) + 1
    rw [Semiring.ofNat_succ]; apply ext <;> simp <;> grind
  ofNat_eq_natCast := by
    intro n; change base (c:=c) (OfNat.ofNat n) = base (n : F)
    rw [Semiring.ofNat_eq_natCast]
  neg_add_cancel := by intros; apply ext <;> simp <;> grind
  sub_eq_add_neg := by intros; rfl
  neg_zsmul := by
    intro i x; change base (c:=c) ((-i : Int) : F) * x = -(base (i : F) * x)
    rw [Ring.intCast_neg]; apply ext <;> simp <;> grind
  zsmul_natCast_eq_nsmul := by
    intro n x; change base (c:=c) ((n : Int) : F) * x = base (n : F) * x
    rw [Ring.intCast_natCast]
  intCast_ofNat := by
    intro n; change base (c:=c) ((OfNat.ofNat n : Int) : F) = base (OfNat.ofNat n)
    rw [Ring.intCast_ofNat]
  intCast_neg := by
    intro i; change base (c:=c) ((-i : Int) : F) = -base (i : F)
    rw [Ring.intCast_neg]; apply ext <;> simp <;> grind
  mul_comm := by intros; apply ext <;> simp <;> grind

end Ext
end Skew.Singer
