import FJ.Combinatorics.PartialHadamards.OuterBasic
import FJ.Combinatorics.PartialHadamards.SignsBasic
import FJ.Combinatorics.PartialHadamards.DesignIndex

/-!
# Skew cores and the first outer design

The identities needed for growth are invariant under simultaneous
permutation of the two indices and under negation. Bordering a core
gives the order `q+1` starting pair with `u=1`.
-/
namespace FJ.Combinatorics.PartialHadamards

open FJ.Lattices.LongShadows

/-- A skew core of order `q` as used in the two recursions. -/
structure SkewCore (q : Nat) where
  Q : Fin q → IntVec q
  skew : ∀ i j, Q i j = -Q j i
  offDiag : ∀ i j, i ≠ j → Q i j = 1 ∨ Q i j = -1
  rowSum : ∀ i, sumFinInt (Q i) = 0
  gram : ∀ i j, dotI (Q i) (Q j) = (if i = j then (q : Int) else 0) - 1

variable {q u N : Nat}

/-- A sum is unchanged when its index is permuted. -/
theorem sumFinInt_permute (π ρ : Fin q → Fin q)
    (hl : ∀ i, ρ (π i) = i) (hr : ∀ i, π (ρ i) = i) (f : IntVec q) :
    sumFinInt (fun i => f (π i)) = sumFinInt f := by
  apply Rat.intCast_inj.mp
  rw [sumFinInt_cast_rat, sumFinInt_cast_rat]
  unfold sumFinRat
  apply sumListRat_map_bij _ _ (List.nodup_finRange _) (List.nodup_finRange _) π ρ
  · exact fun _ _ => List.mem_finRange _
  · exact fun _ _ => List.mem_finRange _
  · exact fun i _ => hl i
  · exact fun i _ => hr i
  · exact fun _ _ => rfl

namespace SkewCore

variable (K : SkewCore q)

@[simp] theorem diag (i : Fin q) : K.Q i i = 0 := by
  have := K.skew i i
  omega

theorem colSum (i : Fin q) : sumFinInt (fun j => K.Q j i) = 0 := by
  rw [sumFinInt_congr (fun j => K.skew j i), sumFinInt_neg, K.rowSum, Int.neg_zero]

theorem square (i j : Fin q) :
    sumFinInt (fun k => K.Q i k * K.Q k j) = 1 - (if i = j then (q : Int) else 0) := by
  have h : sumFinInt (fun k => K.Q i k * K.Q k j) = -dotI (K.Q i) (K.Q j) := by
    rw [dotI, ← sumFinInt_neg]
    apply sumFinInt_congr
    intro k
    rw [K.skew k j, Int.mul_neg]
  rw [h, K.gram]
  omega

def neg : SkewCore q where
  Q i := negInt (K.Q i)
  skew i j := congrArg Neg.neg (K.skew i j)
  offDiag i j h := by
    have := K.offDiag i j h
    unfold negInt
    omega
  rowSum i := by
    unfold negInt
    rw [sumFinInt_neg, K.rowSum, Int.neg_zero]
  gram i j := by
    rw [dotI_neg_left, dotI_neg_right, Int.neg_neg, K.gram]

def permute (π ρ : Fin q → Fin q) (hl : ∀ i, ρ (π i) = i) (hr : ∀ i, π (ρ i) = i) :
    SkewCore q where
  Q i j := K.Q (π i) (π j)
  skew i j := K.skew _ _
  offDiag i j h := K.offDiag _ _ fun e => h (by simpa only [hl] using congrArg ρ e)
  rowSum i := (sumFinInt_permute π ρ hl hr (K.Q (π i))).trans (K.rowSum _)
  gram i j := by
    have he : π i = π j ↔ i = j := ⟨fun h => by simpa only [hl] using congrArg ρ h,
      congrArg π⟩
    refine (sumFinInt_permute π ρ hl hr (fun k => K.Q (π i) k * K.Q (π j) k)).trans ?_
    change dotI (K.Q (π i)) (K.Q (π j)) = _
    simp only [K.gram, he]

/-- The extra leading coordinate has row `(0,1,…,1)`, column its negative. -/
def border (i j : Fin (q+1)) : Int :=
  Fin.cases (Fin.cases 0 (fun _ => 1) j)
    (fun a => Fin.cases (-1) (K.Q a) j) i

@[simp] theorem border_zero_zero : K.border 0 0 = 0 := rfl
@[simp] theorem border_zero_succ (j : Fin q) : K.border 0 j.succ = 1 := rfl
@[simp] theorem border_succ_zero (i : Fin q) : K.border i.succ 0 = -1 := rfl
@[simp] theorem border_succ_succ (i j : Fin q) : K.border i.succ j.succ = K.Q i j := rfl

theorem border_skew (i j : Fin (q+1)) : K.border i j = -K.border j i := by
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp
  exact K.skew _ _

theorem border_offDiag (i j : Fin (q+1)) (h : i ≠ j) :
    K.border i j = 1 ∨ K.border i j = -1 := by
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp_all
  exact K.offDiag _ _ h

theorem border_gram (i j : Fin (q+1)) :
    dotI (K.border i) (K.border j) = if i = j then (q : Int) else 0 := by
  rw [dotI, sumFinInt_succ]
  cases i using Fin.cases <;> cases j using Fin.cases
  · simp only [border_zero_zero, border_zero_succ, Int.zero_mul, Int.one_mul,
      Int.zero_add, ↓reduceIte]
    exact sum_ones q
  · rename_i b
    simp [K.rowSum, Ne.symm (Fin.succ_ne_zero b)]
  · simp [K.rowSum, Fin.succ_ne_zero]
  · rename_i a b
    simp only [border_succ_succ, border_succ_zero, Fin.succ_inj]
    change (-1 : Int) * (-1) + dotI (K.Q a) (K.Q b) = _
    rw [K.gram]
    omega

/-- The identity and bordered skew matrix satisfy all three row products. -/
def seed : OuterDesign q 1 (q+1) where
  X := unitInt
  Y := K.border
  complementary i j := by
    by_cases h : i = j
    · subst j
      have := K.border_skew i i
      exact Or.inl ⟨Or.inl (by simp [unitInt]), by omega⟩
    · exact Or.inr ⟨by simp [unitInt, Ne.symm h], K.border_offDiag _ _ h⟩
  XX i j := by
    rw [dotI_unit_left]
    simp [unitInt]
  YY i j := by simpa using K.border_gram i j
  XY i j := by
    rw [dotI_unit_left, dotI_unit_right, K.border_skew j i]
    omega

end SkewCore

namespace OuterDesign

variable (D : OuterDesign q u N)

/-- The row conditions force the order as soon as the square has a row. -/
theorem order (D : OuterDesign q u N) (hn : 0 < N) : N = (q+1)*u := by
  let i : Fin N := ⟨0, hn⟩
  have h : dotI (D.X i) (D.X i) + dotI (D.Y i) (D.Y i) = (N : Int) := by
    rw [dotI, dotI, ← sumFinInt_add, ← sum_ones]
    apply sumFinInt_congr
    intro j
    rcases D.complementary i j with ⟨hx | hx, hy⟩ | ⟨hx, hy | hy⟩ <;> simp [hx, hy, ones]
  rw [D.XX, D.YY, if_pos rfl, if_pos rfl] at h
  rw [Nat.succ_mul]
  omega

theorem sum_sign (i : Fin N) : IsSign (addInt (D.X i) (D.Y i)) := by
  intro j
  unfold addInt
  rcases D.complementary i j with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> omega

theorem sum_gram (i j : Fin N) :
    dotI (addInt (D.X i) (D.Y i)) (addInt (D.X j) (D.Y j)) =
      if i = j then (N : Int) else 0 := by
  have h := D.XY i j
  have hn := D.order (Nat.zero_lt_of_lt i.isLt)
  rw [Nat.succ_mul] at hn
  rw [dotI_add_left, dotI_add_right, dotI_add_right, D.XX, D.YY]
  split <;> omega

end OuterDesign
end FJ.Combinatorics.PartialHadamards
