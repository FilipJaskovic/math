import FJ.Combinatorics.MaximalDeterminants.GridTransfer

/-! The size condition on the retained rectangle. Erasures use the integer
part of the budget, even when the budget itself is rational. -/

namespace FJ.MaxDet.Recovery

variable {α β : Type} [DecidableEq α] {I R E : List α} {J C L : List β} {S X : Matrix α β}
  {n b k t u : Rat}

structure Edit (I : List α) (J : List β) (S : Matrix α β) (n b : Rat)
    (R E : List α) (C L : List β) (X : Matrix α β) (k : Rat) : Prop
    extends Crop I J S n b R E C L where
  integral : ∀ i ∈ R, ∀ j ∈ C, Integral (X i j)
  cost : energy R C (subM X S) ≤ k*n
  budget : 1 ≤ k
  sparse : 1000000000000*(k+E.length)*k ≤ n

theorem Edit.bounds (e : Edit I J S n b R E C L X k) :
    1000000000000*k ≤ n ∧ 1000000000000*(E.length : Rat) ≤ n ∧ E.length*k ≤ n/2048 := by
  have p := e.budget
  have := e.sparse
  have f : 0 ≤ (E.length : Rat) := Rat.natCast_nonneg
  have := Rat.mul_le_mul_of_nonneg_left p f
  have := Rat.mul_le_mul_of_nonneg_left p (show 0 ≤ k by grind)
  grind

theorem Edit.wide (e : Edit I J S n b R E C L X k) (p : 10000*b ≤ n)
    (a : n ≤ 5*(C.length : Rat)) (c : energy R R (hollow (gram C X)) ≤ b*b) :
    Thin I J S n b R E C L X k := by
  have g := e.bounds
  have := e.rsize
  have := e.pos
  have t := mul_mono (show 0 ≤ n-n/1000 by grind) (show 0 ≤ n/5 by grind)
    (show n-n/1000 ≤ R.length by grind) (show n/5 ≤ C.length by grind)
  have := Rat.mul_le_mul_of_nonneg_right g.1 (Rat.le_of_lt e.pos)
  have := sq_nonneg n
  exact ⟨⟨e.toCrop,e.integral,e.cost,c,by grind,e.budget,by grind,g.2.2⟩,p,e.sparse⟩

omit [DecidableEq α] in
theorem clip_budget (h : Integral u) {B : Nat} (l : u < B+1) : u ≤ B := by
  obtain ⟨z,rfl⟩ := h
  have b : z < (B : Int)+1 := by
    apply Rat.intCast_lt_intCast.mp
    rwa [Rat.intCast_add,Rat.intCast_natCast,Rat.intCast_one]
  rw [← Rat.intCast_natCast]
  exact Rat.intCast_le_intCast.mpr (by omega)

theorem Edit.rounded (e : Edit I J S n b R E C L X k) {B : Nat} (l : k*n < B+1) :
    energy R C (subM X S) ≤ B := by
  apply clip_budget _ (by have := e.cost; grind)
  rw [energy_sum]
  apply integral_sum
  intro i hi
  apply integral_sum
  intro j hj
  have a := (e.integral i hi j hj).sub (e.kept i hi j hj).integral
  exact a.mul a

def leftAfter (r s B : Nat) : Rat := ((r*s-B : Nat) : Rat)

theorem leftAfter_lower (r s B : Nat) : (r : Rat)*s - B ≤ leftAfter r s B := by
  unfold leftAfter
  have h := Rat.natCast_le_natCast.mpr (show r*s ≤ r*s-B+B by omega)
  rw [Rat.natCast_add,Rat.natCast_mul] at h; grind

end FJ.MaxDet.Recovery
