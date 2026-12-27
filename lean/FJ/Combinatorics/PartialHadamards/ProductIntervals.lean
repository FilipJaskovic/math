import FJ.Combinatorics.PartialHadamards.Code
import FJ.Combinatorics.PartialHadamards.ProductIndicator

/-!
# Constraints forcing a sign to be constant on an interval

For the one- and two-line examples, overlapping intervals of length
`m` will force signs to agree. Corrections inside the first `m`
coordinates make the defining generators orthogonal modulo `m`.
-/

namespace FJ.Combinatorics.PartialHadamards.FewRows
open FJ.Lattices.LongShadows

variable {m n l k : Nat} {x a b e f : IntVec n}

/-- Indicator of the coordinates with labels in `[l,l+k)`. -/
def interval (n l k : Nat) : IntVec n :=
  fun i => if l ≤ i.val ∧ i.val < l+k then 1 else 0

theorem interval_indicator (n l k : Nat) : IsIndicator (interval n l k) := by
  intro i
  unfold interval
  split <;> simp

theorem interval_sum (h : l+k ≤ n) : sumFinInt (interval n l k) = k := by
  induction k with
  | zero =>
    apply sumFinInt_zero
    intro i
    unfold interval
    split <;> omega
  | succ k ih =>
    let j : Fin n := ⟨l+k, by omega⟩
    have he : interval n l (k+1) = addInt (interval n l k) (unitInt j) := by
      funext i
      simp only [addInt, interval, unitInt]
      split <;> split <;> split <;> simp only [j, Fin.ext_iff] at * <;> omega
    rw [he]
    unfold addInt
    rw [sumFinInt_add, ih (by omega), sum_unit]
    omega

theorem interval_dot_zero {p q : Nat} (h : l+k ≤ p) :
    dotI (interval n l k) (interval n p q) = 0 := by
  apply sumFinInt_zero
  intro i
  unfold interval
  split <;> split <;> simp <;> omega

theorem interval_dot_one {p q : Nat} (h : l+k = p+1) (hl : l ≤ p)
    (hq : 0 < q) (hn : p < n) :
    dotI (interval n l k) (interval n p q) = 1 := by
  let j : Fin n := ⟨p, hn⟩
  refine Eq.trans ?_ (sum_unit j)
  apply sumFinInt_congr
  intro i
  unfold interval unitInt
  split <;> split <;> split <;> simp only [j, Fin.ext_iff] at * <;> omega

theorem dot_constant (hb : IsIndicator b) {c : Int} (h : ∀ i, b i = 1 → x i = c) :
    dotI x b = c * sumFinInt b := by
  rw [← sumFinInt_mul_left]
  apply sumFinInt_congr
  intro i
  rcases hb i with hi | hi
  · rw [hi]; simp
  · rw [h i hi]

/-- A sign cannot be balanced on a region if it is constant on strictly
more than half of that region. -/
theorem dot_ne_zero (ha : IsIndicator a) (hb : IsIndicator b)
    (hsub : ∀ i, b i = 1 → a i = 1) (hlarge : sumFinInt a < 2 * sumFinInt b)
    (hx : IsSign x) {c : Int} (hc : c = 1 ∨ c = -1) (he : ∀ i, b i = 1 → x i = c) :
    dotI x a ≠ 0 := by
  have hd : IsIndicator (subInt a b) := by
    intro i
    have := ha i
    have := hb i
    have := hsub i
    unfold subInt
    omega
  have hp := (hd.dot_bound hx).1
  have hn := (hd.dot_bound hx.neg).1
  rw [dotI_neg_left] at hn
  rw [dotI_sub_right, dot_constant hb he] at hp hn
  unfold subInt at hp hn
  rw [sumFinInt_sub] at hp hn
  rcases hc with rfl | rfl <;> simp only [Int.one_mul, Int.neg_one_mul] at hp hn <;> omega

/-- An isotropic correction of sum zero on the initial block. -/
structure Correction (m : Nat) (e : IntVec n) : Prop where
  sum : sumFinInt e = 0
  support : ∀ i, m ≤ i.val → e i = 0
  square : (m : Int) ∣ dotI e e

namespace Correction

theorem dot_initial (he : Correction m e) : dotI e (interval n 0 m) = 0 := by
  refine Eq.trans ?_ he.sum
  apply sumFinInt_congr
  intro i
  by_cases h : i.val < m
  · simp [interval, h]
  · simp [he.support i (by omega)]

theorem dot_later (he : Correction m e) (h : m ≤ l) :
    dotI e (interval n l k) = 0 := by
  apply sumFinInt_zero
  intro i
  by_cases hi : l ≤ i.val
  · simp [he.support i (by omega)]
  · simp [interval, hi]

theorem dot_sign (he : Correction m e) {c : Int}
    (hc : ∀ i, i.val < m → x i = c) : dotI x e = 0 := by
  have h : dotI x e = c * sumFinInt e := by
    rw [← sumFinInt_mul_left]
    apply sumFinInt_congr
    intro i
    by_cases hi : i.val < m
    · rw [hc i hi]
    · rw [he.support i (by omega)]; simp
  rw [h, he.sum, Int.mul_zero]

end Correction

/-- Three opposite pairs with zero total. -/
private def pairs (n : Nat) (u v w : Int) : IntVec n := fun i =>
  match i.val with
  | 0 => u
  | 1 => -u
  | 2 => v
  | 3 => -v
  | 4 => w
  | 5 => -w
  | _ => 0

private theorem sum_six (hn : 6 ≤ n) (x : IntVec n) (hx : ∀ i, 6 ≤ i.val → x i = 0) :
    sumFinInt x = x ⟨0, by omega⟩ + (x ⟨1, by omega⟩ + (x ⟨2, by omega⟩ +
      (x ⟨3, by omega⟩ + (x ⟨4, by omega⟩ + x ⟨5, by omega⟩)))) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [IntLattice.sumFinInt_split, sumFinInt_zero (n := s) _ (fun i => hx _ (by simp))]
  rw [sumFinInt_succ, sumFinInt_succ, sumFinInt_succ, sumFinInt_succ,
    sumFinInt_succ, sumFinInt_succ]
  simp only [show ∀ f : Fin 0 → Int, sumFinInt f = 0 from fun _ => rfl, Int.add_zero]
  rfl

private theorem pairs_zero (u v w : Int) (i : Fin n) (h : 6 ≤ i.val) : pairs n u v w i = 0 := by
  unfold pairs
  split <;> omega

private theorem pairs_sum (hn : 6 ≤ n) (u v w : Int) : sumFinInt (pairs n u v w) = 0 := by
  rw [sum_six hn _ (pairs_zero u v w)]
  simp [pairs]; omega

private theorem pairs_dot (hn : 6 ≤ n) (u v w a b c : Int) :
    dotI (pairs n u v w) (pairs n a b c) = 2 * (u*a + v*b + w*c) := by
  rw [dotI, sum_six hn _ (fun i hi => by rw [pairs_zero _ _ _ i hi, Int.zero_mul])]
  simp [pairs, Int.neg_mul_neg]
  omega

/-- The factor four cancels the dot product of two doubled indicators
that overlap in a single position. -/
theorem exists_corrections (hn : n = 4*m) (hm : 5 ≤ m) (hodd : m%2=1) :
    ∃ e f : IntVec n, Correction m e ∧ Correction m f ∧ (m : Int) ∣ dotI e f + 4 := by
  have hs : 6 ≤ n := by omega
  by_cases h5 : m = 5
  · subst m
    refine ⟨pairs n 1 2 0, pairs n (-1) 2 0, ⟨pairs_sum hs _ _ _, ?_, ?_⟩,
      ⟨pairs_sum hs _ _ _, ?_, ?_⟩, ?_⟩
    · intro i hi; unfold pairs; split <;> omega
    · rw [pairs_dot hs]; decide
    · intro i hi; unfold pairs; split <;> omega
    · rw [pairs_dot hs]; decide
    · rw [pairs_dot hs]; decide
  · obtain ⟨u, v, huv⟩ := exists_two_squares_neg_one hodd
    have hd := Int.dvd_mul_of_dvd_right (b := 2) huv
    refine ⟨pairs n u v 1, pairs n u v (-1), ⟨pairs_sum hs _ _ _, ?_, ?_⟩,
      ⟨pairs_sum hs _ _ _, ?_, ?_⟩, ?_⟩
    · exact fun i hi => pairs_zero _ _ _ i (by omega)
    · rw [pairs_dot hs]; simpa using hd
    · exact fun i hi => pairs_zero _ _ _ i (by omega)
    · rw [pairs_dot hs]; simpa using hd
    · rw [pairs_dot hs, show 2 * (u*u + v*v + 1*(-1)) + 4 = 2 * (u*u + v*v + 1) by omega]
      exact hd

end FJ.Combinatorics.PartialHadamards.FewRows
