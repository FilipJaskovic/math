import FJ.Lattices.LongShadows.SupportWeights
import FJ.Lattices.LongShadows.FacesMass

/-!
# Grouping powers by half difference

With the first lift fixed, the second lift ranges over its parts. Summing over the
common norm ball instead allows the order of summation to be reversed, leaving
exactly the signed face mass in each term.
-/

namespace FJ.Lattices.LongShadows.IntLattice.LeadingList

open Classical

variable {n m : Nat} {L : IntLattice n} {a b w : IntVec n}
    (T : L.LeadingList a b w m) (ξ : SignChar n) (J : Fin m → Bool)

/-- Laurent coefficient of the selected twist on pairs. -/
noncomputable def pairCoeff (j : Int) : Rat :=
  PairLaurent.coeff (L.shortestLifts w) T.pairExp (T.pairWeight ξ J) j

private theorem sum_half_differences {x : IntVec n} (hx : x ∈ L.shortestLifts w)
    (g : IntVec n → Rat) :
    sumListRat ((L.shortestLifts w).map fun y => g (pairHalf x y)) =
    sumListRat ((L.ballList (L.normNat w)).map fun z => if L.dotI x z = L.normI z then g z else 0) := by
  have hn := (L.mem_shortestLifts.mp hx).2
  calc
    _ = sumListRat ((L.partsOf x).map g) := by
      apply sumListRat_map_bij _ _ (L.shortestLifts_nodup _) (L.partsOf_nodup _)
        (pairHalf x) (fun z => subInt x (smulInt 2 z))
      · intro y hy
        rw [L.mem_partsOf, L.part_to_lift_iff, pairHalf_spec hx hy, hn]
        exact (L.mem_shortestLifts.mp hy).2
      · intro z hz
        exact lift_of_part hx (L.mem_partsOf.mp hz)
      · exact fun _ hy => pairHalf_spec hx hy
      · exact fun z _ => pairHalf_sub x z
      · exact fun _ _ => rfl
    _ = _ := by
      have hN : L.normNat x = L.normNat w := congrArg Int.toNat hn
      rw [partsOf, hN]
      generalize L.ballList (L.normNat w) = I
      induction I with
      | nil => rfl
      | cons z I ih =>
        by_cases h : L.dotI x z = L.normI z <;> simp [IsPart, h, Rat.zero_add] at ih ⊢ <;> rw [ih]

/-- Every factor except the modified ordinary sign depends only on the half difference. -/
theorem pairCoeff_faces (j : Int) :
    T.pairCoeff ξ J j = sumListRat ((L.ballList (L.normNat w)).map fun z =>
      if j = T.faceExp z then T.faceMass z * T.faceFactor ξ J z else 0) := by
  unfold pairCoeff PairLaurent.coeff
  let g (x z : IntVec n) :=
    if j = T.faceExp z then T.eps x * T.faceFactor ξ J z else 0
  have hinner : ∀ x ∈ L.shortestLifts w,
      sumListRat ((L.shortestLifts w).map fun y =>
        if j = T.pairExp x y then T.pairWeight ξ J x y else 0) =
      sumListRat ((L.ballList (L.normNat w)).map fun z =>
        if L.dotI x z = L.normI z then g x z else 0) := by
    intro x hx
    rw [← sum_half_differences hx]
    apply sumListRat_map_congr
    intro y hy
    rw [T.pairWeight_eq ξ J hx hy]
    rfl
  rw [sumListRat_map_congr _ hinner, sumListRat_map_swap]
  apply sumListRat_map_congr
  intro z _
  by_cases hj : j = T.faceExp z
  · rw [if_pos hj, faceMass, ← sumListRat_map_mul_right]
    apply sumListRat_map_congr
    intro x _
    by_cases h : L.dotI x z = L.normI z <;> simp [g, hj, h]
  · rw [if_neg hj]
    apply sumListRat_map_zero
    intro x _
    simp [g, hj]

/-- Reflection of exponents makes all terms above twice the loss cancel
as soon as the negative powers have canceled. -/
theorem pairCoeff_reflect (j : Int) :
    T.pairCoeff ξ J j = flipFactor w L ξ J * T.pairCoeff ξ J (((2 * L.loss w : Nat) : Int) - j) := by
  have hneg : ∀ y ∈ L.shortestLifts w, negInt y ∈ L.shortestLifts w :=
    fun _ hy => pair_neg_mem hy
  have hinv : ∀ y ∈ L.shortestLifts w, negInt (negInt y) = y := by
    intro y _
    funext i
    simp [negInt]
  unfold pairCoeff PairLaurent.coeff
  rw [← sumListRat_map_mul_left]
  apply sumListRat_map_congr
  intro x hx
  rw [← sumListRat_map_mul_left]
  symm
  apply sumListRat_map_bij _ _ (L.shortestLifts_nodup _) (L.shortestLifts_nodup _)
    negInt negInt hneg hneg hinv hinv
  intro y hy
  rw [T.pairExp_neg hx hy, T.pairWeight_neg ξ J x hy]
  split <;> split <;> first | omega | rfl | exact Rat.mul_zero _

theorem support_of_coeff_ne_zero
    (hn : ∀ j, j < 0 → T.pairCoeff ξ J j = 0)
    (h0 : T.pairCoeff ξ J 0 ≠ 0) :
    L.loss w + ((List.finRange m).filter J).length ≤ L.twistedDeficit ξ w := by
  have hσ := (L.sigma_parity T.hw).2
  have hd : 2 * L.loss w ≤ L.normNat w := by omega
  have hz : ∀ j, j < 0 ∨ ((2 * L.loss w : Nat) : Int) < j → T.pairCoeff ξ J j = 0 := by
    intro j hj
    rcases hj with hj | hj
    · exact hn j hj
    · rw [T.pairCoeff_reflect ξ J j, hn _ (by omega), Rat.mul_zero]
  have h := PairLaurent.order_bound (L.shortestLifts w) T.pairExp (T.pairWeight ξ J) hd
    (fun _ hx _ hy => T.pairExp_bounds hx hy) hz h0
    (fun _ hx _ hy => T.pairExp_symm hx hy)
    (fun _ hx _ hy => T.pairWeight_parity ξ J hx hy) (T.pairMoment_zero ξ J)
  have := outside_length J
  have := T.length_eq
  unfold twistedDeficit
  omega

end FJ.Lattices.LongShadows.IntLattice.LeadingList
