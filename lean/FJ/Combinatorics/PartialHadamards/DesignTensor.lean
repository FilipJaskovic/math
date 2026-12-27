import FJ.Combinatorics.PartialHadamards.DesignIntegral

/-!
# The two matrix transforms in the tensor bound

The sum of their values is twice the first transform. Its squared row
length is `u`, so reduction modulo any `p` coprime to `2u` is injective.
-/
namespace FJ.Combinatorics.PartialHadamards.OuterDesign

open FJ.Lattices.LongShadows

variable {p q u N : Nat} (D : OuterDesign q u N)

theorem dot_comb_X (v : IntVec N) (i : Fin N) :
    dotI (linCombInt v D.X) (D.X i) = (u : Int) * v i := by
  rw [dotI_linComb_left]
  refine Eq.trans ?_ (sumFinInt_single i fun j => (u : Int) * v j)
  exact sumFinInt_congr fun j => by
    by_cases h : j = i <;> simp [D.XX, h, Int.mul_comm]

theorem sum_diff_injective (h2 : Nat.Coprime p 2) (hu : Nat.Coprime p u)
    (v : IntVec N)
    (hs : ∀ j, (p : Int) ∣ linCombInt v (fun i => addInt (D.X i) (D.Y i)) j)
    (hd : ∀ j, (p : Int) ∣ linCombInt v (fun i => subInt (D.X i) (D.Y i)) j) :
    ∀ i, (p : Int) ∣ v i := by
  have hx (j : Fin N) : (p : Int) ∣ 2 * linCombInt v D.X j := by
    have h := Int.dvd_add (hs j) (hd j)
    simp only [linCombInt, addInt, subInt, Int.mul_add, Int.mul_sub,
      sumFinInt_add, sumFinInt_sub] at h
    have e (x y : Int) : x + y + (x - y) = 2*x := by omega
    rw [e] at h
    exact h
  intro i
  have h : (p : Int) ∣ ((2*u : Nat) : Int) * v i := by
    rw [Int.natCast_mul, Int.mul_assoc, ← D.dot_comb_X, dotI, ← sumFinInt_mul_left]
    apply Separation.sum_dvd
    intro j
    rw [← Int.mul_assoc]
    exact Int.dvd_mul_of_dvd_left (hx j)
  apply Int.natAbs_dvd_natAbs.mp
  apply (h2.mul_right hu).dvd_of_dvd_mul_left
  rw [← Int.natAbs_natCast (2*u), ← Int.natAbs_mul]
  exact Int.natAbs_dvd_natAbs.mpr h

end FJ.Combinatorics.PartialHadamards.OuterDesign
