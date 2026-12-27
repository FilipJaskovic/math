import FJ.Combinatorics.HadamardOrders.RatioMap
/-! Multiplicative characters taking values in the signs or in Z/4Z. -/
namespace Skew.Singer
open Lean.Grind Index
set_option linter.unusedSectionVars false

variable {F : Type} [CommRing F] [Domain F] [Index F] {g : F}

/-- An assignment on the powers of a generator descends whenever it
is constant on residue classes modulo a divisor of the order. -/
theorem descend (h : Order g (size F-1)) {A : Type} (z : A) (f : Nat → A)
    {d : Nat} (hd : d ∣ size F-1) (per : ∀ i j, i%d = j%d → f i = f j) :
    ∃ χ : F → A, χ 0 = z ∧ ∀ i : Nat, χ (g ^ i) = f i := by
  classical
  have p := card_gt F
  have v : ∀ x : F, ∃ a : A, (x = 0 → a = z) ∧ ∀ i : Nat, g ^ i = x → a = f i := by
    intro x
    by_cases hz : x = 0
    · exact ⟨z,fun _ => rfl,fun i e => False.elim (pow_ne h.nonzero i (e.trans hz))⟩
    obtain ⟨j,_,e⟩ := h.generate (by omega) hz
    refine ⟨f j,fun t => False.elim (hz t),fun i k => per _ _ ?_⟩
    rw [← Nat.mod_mod_of_dvd j hd,← Nat.mod_mod_of_dvd i hd,
        (h.eq_iff j i).mp (e.trans k.symm)]
  obtain ⟨χ,l⟩ := Classical.axiomOfChoice v
  exact ⟨χ,(l 0).1 rfl,fun i => (l _).2 i rfl⟩

def parity (m : Nat) : Int := if m % 2 = 0 then 1 else -1

structure Binary (g : F) (χ : F → Int) : Prop where
  zero : χ 0 = 0
  power : ∀ i : Nat, χ (g ^ i) = parity i
  sign : ∀ x : F, x ≠ 0 → Sign (χ x)
  prod : ∀ x y, χ (x*y) = χ x * χ y
  minus : ∀ x, χ (-x) = -χ x

theorem binary_character (h : Order g (size F-1)) (e : size F % 4 = 3) :
    ∃ χ : F → Int, Binary g χ := by
  obtain ⟨χ,z,p⟩ := descend h (0 : Int) parity (d:=2)
    (by omega) (by intro i j k; simp [parity,k])
  have t := card_gt F
  have s : ∀ x y, χ (x*y) = χ x * χ y := by
    intro x y
    by_cases hx : x = 0
    · rw [hx,Semiring.zero_mul,z,Int.zero_mul]
    by_cases hy : y = 0
    · rw [hy,Semiring.mul_zero,z,Int.mul_zero]
    obtain ⟨i,_,rfl⟩ := h.generate (by omega) hx
    obtain ⟨j,_,rfl⟩ := h.generate (by omega) hy
    rw [← Semiring.pow_add,p,p,p]
    unfold parity; split <;> split <;> split <;> omega
  refine ⟨χ,z,p,?_,s,?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := h.generate (by omega) hx
    rw [p]; unfold Sign parity; split <;> omega
  · intro x
    have r : -x = -1 * x := by grind
    rw [r,s,← h.middle ((size F-1)/2) (by omega),p]
    unfold parity; rw [if_neg (by omega)]; grind

structure PhaseLaw (g : F) (d : Nat) (χ : F → Fin 4) : Prop where
  power : ∀ i : Nat, χ (g ^ i) = Fin.ofNat 4 (d*i)
  prod : ∀ {x y}, x ≠ 0 → y ≠ 0 → χ (x*y) = χ x + χ y
  neg : ∀ {x}, x ≠ 0 → χ (-x) = χ x + Fin.ofNat 4 (2*d)

theorem phase_character (h : Order g (size F-1)) (e : size F % 8 = 5) (d : Nat) :
    ∃ χ : F → Fin 4, PhaseLaw g d χ := by
  have a : ∀ i j : Nat, i%4 = j%4 → Fin.ofNat 4 (d*i) = Fin.ofNat 4 (d*j) := by
    intro i j f
    apply Fin.ext
    rw [Fin.val_ofNat,Fin.val_ofNat,Nat.mul_mod d i,Nat.mul_mod d j,f]
  obtain ⟨χ,_,p⟩ := descend h (0 : Fin 4) _ (d:=4) (by omega) a
  have t := card_gt F
  have s : ∀ {x y : F}, x ≠ 0 → y ≠ 0 → χ (x*y) = χ x + χ y := by
    intro x y hx hy
    obtain ⟨i,_,rfl⟩ := h.generate (by omega) hx
    obtain ⟨j,_,rfl⟩ := h.generate (by omega) hy
    rw [← Semiring.pow_add,p,p,p]
    apply Fin.ext
    rw [Fin.val_add,Fin.val_ofNat,Fin.val_ofNat,Fin.val_ofNat,Nat.mul_add,Nat.add_mod]
  refine ⟨χ,p,@s,?_⟩
  intro x hx
  have r : -x = x * -1 := by grind
  have u : (-1 : F) ≠ 0 := by
    intro k; exact Domain.nz (F:=F) (by grind)
  rw [r,s hx u,← h.middle ((size F-1)/2) (by omega),p,a _ 2 (by omega),Nat.mul_comm d]

end Skew.Singer
