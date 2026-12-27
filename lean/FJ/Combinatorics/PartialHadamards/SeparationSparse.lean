import FJ.Combinatorics.PartialHadamards.SeparationRank

/-!
# Four-row independence modulo three

For a column of a linear combination of rows, charge a missing entry
by the square of its coefficient. The total charge is u times the
squared length of the coefficient vector. Comparing it with the norm
of the combination proves the obstruction for every q greater than
nine, including both local widths of the paper.
-/

namespace FJ.Combinatorics.PartialHadamards.OuterDesign

open FJ.Lattices.LongShadows

variable {q u N : Nat}

namespace Separation

theorem norm_nonneg (z : IntVec N) : 0 ≤ dotI z z := by
  rw [dotI_std]
  exact (IntLattice.stdLattice _).normI_nonneg z

theorem norm_pos {z : IntVec N} (hz : z ≠ zeroInt N) : 0 < dotI z z := by
  have hn := norm_nonneg z
  have he : dotI z z ≠ 0 := by
    rw [dotI_std]
    exact fun h => hz (((IntLattice.stdLattice _).normI_eq_zero_iff z).mp h)
  omega

theorem le_square (a : Int) : a ≤ a*a := by
  by_cases h : a ≤ 0
  · exact Int.le_trans h (int_sq_nonneg a)
  have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ a by omega) (show 0 ≤ a by omega)
  omega

theorem sum_bounds (v : IntVec N) : -dotI v v ≤ sumFinInt v ∧ sumFinInt v ≤ dotI v v := by
  refine ⟨?_, sum_mono fun i => le_square (v i)⟩
  have h : sumFinInt (fun i => -v i) ≤ dotI v v := sum_mono fun i => by
    simpa [Int.neg_mul_neg] using le_square (-v i)
  rw [sumFinInt_neg] at h
  omega

theorem indicator_count (p : Fin N → Bool) :
    sumFinInt (fun i => if p i then 1 else 0) = ((List.finRange N).filter p).length := by
  unfold sumFinInt
  generalize List.finRange N = l
  induction l with
  | nil => rfl
  | cons i l ih =>
    cases h : p i <;> simp [h, ih] <;> omega

/-- Missing square mass in the j-th column of Y. -/
private def charge (D : OuterDesign q u N) (z : IntVec N) (j : Fin N) : Int :=
  sumFinInt fun i => (z i * D.X i j) * (z i * D.X i j)

private theorem charge_total (D : OuterDesign q u N) (z : IntVec N) :
    sumFinInt (charge D z) = u * dotI z z := by
  unfold charge
  rw [sumFinInt_swap, dotI, ← sumFinInt_mul_left]
  apply sumFinInt_congr
  intro i
  have hh := D.XX i i
  rw [if_pos rfl] at hh
  rw [← hh, dotI, ← sumFinInt_mul_right]
  exact sumFinInt_congr fun _ => by ac_rfl

private theorem column_bounds (D : OuterDesign q u N) (z : IntVec N) (j : Fin N) :
    let k := dotI z z
    let e := charge D z j
    let t := linCombInt z D.Y j
    0 ≤ e ∧ -(k-e) ≤ t ∧ t ≤ k-e ∧ (k-e)%2 = t%2 := by
  let v : IntVec N := fun i => z i * D.Y i j
  have h : dotI v v + charge D z j = dotI z z := by
    unfold dotI charge
    rw [← sumFinInt_add]
    apply sumFinInt_congr
    intro i
    rcases D.complementary i j with ⟨h | h, he⟩ | ⟨h, he | he⟩ <;>
      simp [v, h, he, Int.neg_mul_neg]
  have hb := sum_bounds v
  have hp := dotI_self_mod_two v
  refine ⟨norm_nonneg (fun i => z i * D.X i j), ?_⟩
  change -(dotI z z - charge D z j) ≤ sumFinInt v ∧
    sumFinInt v ≤ dotI z z - charge D z j ∧ (dotI z z - charge D z j)%2 = sumFinInt v%2
  omega

private theorem even_column {k e t : Int} (hk : k ≤ 4) (he : k%2 = 0)
    (ht : 3 ∣ t) (h : 0 ≤ e ∧ -(k-e) ≤ t ∧ t ≤ k-e ∧ (k-e)%2 = t%2) :
    t*t ≤ 9*e := by
  by_cases hz : t = 0
  · rw [hz]; omega
  have ha : e ≥ 1 ∧ (t = 3 ∨ t = -3) := by omega
  rcases ha.2 with rfl | rfl <;> omega

private theorem odd_column {k e t : Int} (he : k%2 ≠ 0) (ht : 3 ∣ t)
    (h : 0 ≤ e ∧ -(k-e) ≤ t ∧ t ≤ k-e ∧ (k-e)%2 = t%2) :
    9 ≤ t*t + 9*e := by
  by_cases hz : e = 0
  · obtain ⟨a, rfl⟩ := ht
    have := int_sq_pos (show a ≠ 0 by omega)
    rw [show 3*a*(3*a) = 9*(a*a) by grind]
    omega
  have := int_sq_nonneg t
  omega

private def small (x : Int) : Int := (x+1)%3 - 1

private theorem small_comb (D : OuterDesign q u N) {z : IntVec N}
    (hmod : ∀ j, (3 : Int) ∣ linCombInt z D.Y j) :
    ∀ j, (3 : Int) ∣ linCombInt (fun i => small (z i)) D.Y j := by
  intro j
  have h : (3 : Int) ∣ linCombInt (fun i => small (z i)) D.Y j - linCombInt z D.Y j := by
    unfold linCombInt
    rw [← sumFinInt_sub]
    apply sum_dvd
    intro i
    rw [← Int.sub_mul]
    exact Int.dvd_mul_of_dvd_left (by dsimp only [small]; omega)
  have := Int.dvd_add h (hmod j)
  rwa [Int.sub_add_cancel] at this

end Separation

open Separation

/-- A nonzero integer combination vanishing modulo three needs squared
coefficient norm at least five. Coefficients need not be signs. -/
theorem norm_ge_five (D : OuterDesign q u N) (hq : 9 < q) (hu : 0 < u)
    (hn : N = (q+1)*u) {z : IntVec N} (hz : z ≠ zeroInt N)
    (hmod : ∀ j, (3 : Int) ∣ linCombInt z D.Y j) : 5 ≤ dotI z z := by
  have hk := norm_pos hz
  have hu' : (0 : Int) < u := by omega
  apply Classical.byContradiction
  intro hlt
  by_cases hp : dotI z z % 2 = 0
  · have hs : dotI (linCombInt z D.Y) (linCombInt z D.Y) ≤
        sumFinInt (fun j => 9 * charge D z j) :=
      sum_mono fun j => even_column (by omega) hp (hmod j) (column_bounds D z j)
    rw [D.norm_comb_Y, Int.natCast_mul, Int.mul_assoc, sumFinInt_mul_left, charge_total] at hs
    have := Int.mul_lt_mul_of_pos_right (show (9 : Int) < q by omega) (Int.mul_pos hu' hk)
    omega
  · have hs : sumFinInt (fun _ : Fin N => (9 : Int)) ≤ sumFinInt (fun j =>
        linCombInt z D.Y j * linCombInt z D.Y j + 9 * charge D z j) :=
      sum_mono fun j => odd_column hp (hmod j) (column_bounds D z j)
    rw [sum_const, sumFinInt_add, sumFinInt_mul_left, charge_total, ← dotI, D.norm_comb_Y,
      Int.natCast_mul] at hs
    have he : (N : Int) = ((q : Int)+1)*u := by rw [hn]; simp
    have h : ((q : Int)+1)*9*u ≤ ((q : Int)+9)*dotI z z*u := by
      rw [he] at hs
      grind
    have hsmall := Int.le_of_mul_le_mul_right h hu'
    have hbound := Int.mul_le_mul_of_nonneg_left (show dotI z z ≤ 4 by omega)
      (show (0 : Int) ≤ q+9 by omega)
    omega

/-- Every set of at most four rows of Y is independent over F₃. -/
theorem independentMod_three (D : OuterDesign q u N) (hq : 9 < q) (hu : 0 < u)
    (hn : N = (q+1)*u) (P : Fin N → Prop)
    (hP : ∀ I : List (Fin N), I.Nodup → (∀ i ∈ I, P i) → I.length ≤ 4) :
    D.IndependentMod P 3 := by
  classical
  intro z hz hmod i
  let p := fun i => decide (P i)
  let v := fun i => small (z i)
  have hk : dotI v v ≤ sumFinInt (fun i => if p i then 1 else 0) := by
    apply sum_mono
    intro j
    by_cases h : P j
    · have hsmall : v j = -1 ∨ v j = 0 ∨ v j = 1 := by unfold v small; omega
      simp only [p, h, decide_true, if_true]
      rcases hsmall with h | h | h <;> rw [h] <;> decide
    · simp [p, v, h, hz j h, small]
  rw [indicator_count] at hk
  have hl := hP ((List.finRange N).filter p) ((List.nodup_finRange N).filter p)
    (fun _ hi => of_decide_eq_true (List.mem_filter.mp hi).2)
  have he : v = zeroInt N := by
    apply Classical.byContradiction
    intro hne
    have := D.norm_ge_five hq hu hn hne (small_comb D hmod)
    omega
  have hi : small (z i) = 0 := congrFun he i
  unfold small at hi
  change (3 : Int) ∣ z i
  omega

end FJ.Combinatorics.PartialHadamards.OuterDesign
