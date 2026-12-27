import FJ.Combinatorics.HadamardOrders.Cyclic
/-! Prime fields and the two elementary facts about primitive elements
needed for a quadratic extension. -/
namespace Skew.Singer
open Lean.Grind Index
set_option linter.unusedSectionVars false

structure Prime (p : Nat) : Prop where
  gt : 1 < p
  divisor : ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

theorem Prime.neZero {p : Nat} (h : Prime p) : NeZero p :=
  ⟨by have := h.gt; omega⟩

theorem Prime.domain {p : Nat} [NeZero p] (h : Prime p) :
    Domain (Fin p) := by
  constructor
  · intro e
    have := congrArg Fin.val e
    change 1 % p = 0 at this
    rw [Nat.mod_eq_of_lt h.gt] at this; omega
  · intro x y hx hy e
    have cp : p.Coprime x.val := by
      rcases h.divisor _ (Nat.gcd_dvd_left p x.val) with g|g
      · exact g
      have t := Nat.gcd_dvd_right p x.val
      rw [g] at t
      exact False.elim (hx (Fin.ext (Nat.eq_zero_of_dvd_of_lt t x.isLt)))
    have eq := congrArg Fin.val e
    rw [Fin.val_mul, Fin.val_zero] at eq
    have d := cp.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero eq)
    exact hy (Fin.ext (Nat.eq_zero_of_dvd_of_lt d y.isLt))

variable {F : Type} [CommRing F] [Domain F] {x : F} {a : Nat}

theorem square_one {z : F} (h : z * z = 1) (ne : z ≠ 1) : z = -1 := by
  apply cancel (sub_ne ne)
  grind

theorem Order.middle (u : Order x a) (k : Nat) (e : a = 2*k) : x ^ k = -1 := by
  have p := u.pos
  apply square_one
  · rw [← Semiring.pow_add,← Nat.two_mul,← e,u.last]
  exact u.no_return _ (by omega) (by omega)

theorem Order.odd_sign (u : Order x a) (k : Nat) (e : a = 2*k) :
    (1 : F) ≠ -1 := by
  intro h
  have p := u.pos
  exact u.no_return k (by omega) (by omega) ((u.middle k e).trans h.symm)

class NonSquare (x : F) : Prop where
  ne : ∀ y : F, y * y ≠ x

theorem Order.nonSquare [Index F] (u : Order x a) (q : size F = a+1)
    (k : Nat) (e : a = 2*k) : NonSquare x := by
  constructor
  intro y f
  have hy : y ≠ 0 := by
    intro hz; apply u.nonzero
    rw [← f,hz,Semiring.zero_mul]
  have t := norm_one hy
  rw [q, Nat.add_sub_cancel, e, Nat.two_mul, Semiring.pow_add,
      ← CommSemiring.mul_pow, f, u.middle k e] at t
  exact u.odd_sign k e t.symm

theorem nonSquare_exists [Index F] (k : Nat) (e : size F = 2*k+1) :
    ∃ c : F, NonSquare c := by
  obtain ⟨x,g⟩ := primitive F
  exact ⟨x,g.nonSquare (by omega) k (by omega)⟩

theorem field_pow [Index F] (z : F) : z ^ size F = z := by
  have t : 0 < size F := by
    have h := mem (0 : F)
    exact List.length_pos_of_mem h
  have e : size F = size F-1+1 := by omega
  calc
    _ = z ^ (size F-1+1) := congrArg (z ^ ·) e
    _ = _ := by
      rw [Semiring.pow_succ]
      by_cases h : z = 0
      · rw [h,Semiring.mul_zero]
      rw [norm_one h,Semiring.one_mul]

end Skew.Singer
