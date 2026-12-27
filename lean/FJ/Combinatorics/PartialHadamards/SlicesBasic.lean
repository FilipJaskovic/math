import FJ.Combinatorics.PartialHadamards.DesignIntegral

/-!
# Admissible vectors in the row recursion

All vectors in this section are represented by integer numerators.
The positive common denominator is denoted by `c`. With this convention
a sign is represented by either `c` or `-c`.
-/
namespace FJ.Combinatorics.PartialHadamards.Slices

open FJ.Lattices.LongShadows OuterDesign.Separation

def Sign (c : Nat) (x : Int) : Prop := x = (c : Int) ∨ x = -(c : Int)

def Ternary (c : Nat) (x : Int) : Prop := x = 0 ∨ Sign c x

def Complement (c : Nat) (x y : Int) : Prop :=
  (Sign c x ∧ y = 0) ∨ (x = 0 ∧ Sign c y)

def Supported {N : Nat} (P : Fin N → Prop) (v : IntVec N) : Prop :=
  ∀ i, ¬ P i → v i = 0

def Admissible {u N : Nat} (D : OuterDesign 27 u N) (c : Nat) (v : IntVec N) : Prop :=
  ∀ j, Complement c (linCombInt v D.X j) (linCombInt v D.Y j)

variable {c u N : Nat} {x y : Int} {D : OuterDesign 27 u N} {v : IntVec N}

theorem Sign.ne (h : Sign c x) (hc : 0 < c) : x ≠ 0 := by unfold Sign at h; omega

theorem Sign.sq (h : Sign c x) : x * x = (c : Int) * c := by
  rcases h with h | h <;> grind

theorem Sign.neg (h : Sign c x) : Sign c (-x) := by unfold Sign at *; omega

theorem Sign.mul (h : x = 1 ∨ x = -1) (c : Nat) : Sign c (c * x) := by
  rcases h with h | h <;> simp [Sign, h]

theorem Ternary.dvd (h : Ternary c x) : (c : Int) ∣ x := by
  rcases h with h | h | h <;> simp [h]

theorem Complement.left (h : Complement c x y) : Ternary c x :=
  h.elim (fun h => Or.inr h.1) (fun h => Or.inl h.1)

theorem Complement.right (h : Complement c x y) : Ternary c y :=
  h.elim (fun h => Or.inl h.2) (fun h => Or.inr h.2)

theorem Complement.swap (h : Complement c x y) : Complement c y x :=
  h.elim (fun h => Or.inr h.symm) (fun h => Or.inl h.symm)

theorem Complement.sq (h : Complement c x y) : x * x + y * y = (c : Int) * c := by
  rcases h with ⟨h, rfl⟩ | ⟨rfl, h⟩ <;> simp [h.sq]

theorem Complement.add (h : Complement c x y) : Sign c (x + y) := by
  unfold Complement Sign at *
  omega

theorem Complement.sub (h : Complement c x y) : Sign c (x - y) := by
  unfold Complement Sign at *
  omega

theorem Complement.of_signs (h : Sign c (x + y)) (h' : Sign c (x - y)) :
    Complement c x y := by
  unfold Complement Sign at *
  omega

theorem dot_comb_X (D : OuterDesign 27 u N) (v : IntVec N) (i : Fin N) :
    dotI (linCombInt v D.X) (D.X i) = (u : Int) * v i := by
  rw [dotI_linComb_left]
  refine Eq.trans ?_ (sumFinInt_single i fun j => (u : Int) * v j)
  exact sumFinInt_congr fun j => by
    by_cases h : j = i <;> simp [D.XX, h, Int.mul_comm]

theorem norm_comb_X (D : OuterDesign 27 u N) (v : IntVec N) :
    dotI (linCombInt v D.X) (linCombInt v D.X) = (u : Int) * dotI v v := by
  rw [dotI_linComb_right, dotI, ← sumFinInt_mul_left]
  exact sumFinInt_congr fun i => by rw [dot_comb_X, Int.mul_left_comm]

theorem total {a b : IntVec N} (h : ∀ j, Complement c (a j) (b j)) :
    dotI a a + dotI b b = (N : Int) * ((c : Int) * c) := by
  rw [dotI, dotI, ← sumFinInt_add, ← sum_const]
  exact sumFinInt_congr fun j => (h j).sq

theorem Admissible.sq (h : Admissible D c v) (hu : 0 < u) (hn : N = 28*u) :
    dotI v v = (c : Int) * c := by
  have hh := total h
  rw [norm_comb_X, D.norm_comb_Y, ← Int.add_mul] at hh
  have he : (u : Int) + ((27*u : Nat) : Int) = (N : Int) := by omega
  rw [he] at hh
  exact Int.eq_of_mul_eq_mul_left (by omega) hh

theorem integral_of_ternary (h : ∀ j, Ternary c (linCombInt v D.Y j)) (i : Fin N) :
    (c : Int) ∣ ((27*u : Nat) : Int) * v i := by
  rw [← D.dot_comb_Y]
  exact sum_dvd fun j => Int.dvd_mul_of_dvd_left (h j).dvd

theorem Admissible.integral (h : Admissible D c v) (i : Fin N) :
    (c : Int) ∣ ((27*u : Nat) : Int) * v i :=
  integral_of_ternary (fun j => (h j).right) i

end FJ.Combinatorics.PartialHadamards.Slices
