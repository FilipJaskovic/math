import FJ.Combinatorics.PartialHadamards.ProductProjection

/-!
# Shortest odd lifts and the residual

Translating by a sign changes the inner product with that sign by the
width. A shortest odd lift must therefore pair to exactly `±m` with
every sign in the code. This gives an integral vector orthogonal to the
chosen rows whose square measures the slack in Bessel's inequality.
-/

namespace FJ.Combinatorics.PartialHadamards
open FJ.Lattices.LongShadows

variable {m n : Nat} {E : ModCode m n} {F : List (IntVec n)} {a x : IntVec n}

/-- Subtracting a sign preserves the parity of the sum at even width. -/
private theorem odd_sub_sign (hn : n = 4*m) (ha : E.IsOddLift a)
    (hx : IsSign x) (hxe : x ∈ E) : E.IsOddLift (subInt a x) := by
  refine ⟨E.sub_mem ha.1 hxe, ?_⟩
  have hp := dotI_self_mod_two x
  rw [hx.dot_self] at hp
  unfold subInt
  rw [sumFinInt_sub]
  have := ha.2
  omega

private theorem pairing_le_twice (hn : n = 4*m) (ha : E.IsOddLift a)
    (hmin : ∀ b, E.IsOddLift b → dotI a a ≤ dotI b b)
    (hx : IsSign x) (hxe : x ∈ E) : dotI x a ≤ 2*m := by
  have h := hmin _ (odd_sub_sign hn ha hx hxe)
  rw [dotI_sub_left, dotI_sub_right, dotI_sub_right, dotI_comm a x, hx.dot_self] at h
  omega

/-- All sign pairings are sharp at a shortest odd lift, even for signs
which are not balanced. -/
theorem ModCode.IsOddLift.shortest_pairing (ha : E.IsOddLift a) (hn : n = 4*m)
    (hm : 0 < m) (hE : E.IsIsotropic)
    (hmin : ∀ b, E.IsOddLift b → dotI a a ≤ dotI b b)
    (hx : IsSign x) (hxe : x ∈ E) :
    dotI x a = m ∨ dotI x a = -(m : Int) := by
  obtain ⟨k, hk, hpair⟩ := ha.odd_pairing hE hx hxe
  have hpos := pairing_le_twice hn ha hmin hx hxe
  have hneg := pairing_le_twice hn ha hmin hx.neg (E.neg_mem hxe)
  rw [dotI_neg_left, hpair, ← Int.mul_neg, Int.mul_comm 2] at hneg
  rw [hpair, Int.mul_comm 2] at hpos
  have hk1 := Int.le_of_mul_le_mul_left hpos (by omega)
  have hk2 := Int.le_of_mul_le_mul_left hneg (by omega)
  rcases show k = 1 ∨ k = -1 by omega with rfl | rfl <;> simp [hpair]

/-- At odd modulus, four times a vector belongs to a lifted module
precisely when that vector does. -/
theorem ModCode.cancel_four (E : ModCode m n) (hodd : m%2=1)
    (hx : smulInt 4 x ∈ E) : x ∈ E := by
  apply E.cancel_two hodd
  apply E.cancel_two hodd
  rw [show smulInt 2 (smulInt 2 x) = smulInt 4 x by
    funext j; simp only [smulInt]; omega]
  exact hx

theorem ModCode.IsCode.scaled_mu_eq (hE : E.IsCode) (hn : n = 4*m)
    (hm : 3 ≤ m) (hodd : m%2=1) :
    4 * (E.mu : Int) = m * ((n : Int) - 8*E.d) := by
  have h := congrArg Int.ofNat (hE.mu_add hn hm hodd)
  change ((E.mu + 2*m*E.d : Nat) : Int) = ((m*m : Nat) : Int) at h
  simp only [Int.natCast_add, Int.natCast_mul] at h
  rw [show (n : Int) = 4*m by omega]
  grind

/-- Unscaled orthogonal projection error for a shortest odd lift. -/
def rowResidual (F : List (IntVec n)) (a : IntVec n) (w : IntVec n → Int) : IntVec n :=
  subInt (smulInt 4 a) (rowSum F w)

namespace IsPartialHadamard

variable {w : IntVec n → Int}

theorem residual_orth (hF : IsPartialHadamard F) (hn : n = 4*m) (hm : 0 < m)
    (hpair : ∀ x ∈ F, dotI x a = m * w x) (hx : x ∈ F) :
    dotI x (rowResidual F a w) = 0 := by
  rw [rowResidual, dotI_sub_right, dotI_smul_right, hpair x hx,
    hF.dot_rowSum (by omega) hx, show (n : Int) = 4*m by omega, Int.mul_assoc, Int.sub_self]

theorem residual_sq (hF : IsPartialHadamard F) (hn : n = 4*m) (hm : 0 < m)
    (hw : ∀ x ∈ F, w x = 1 ∨ w x = -1) (hpair : ∀ x ∈ F, dotI x a = m * w x) :
    dotI (rowResidual F a w) (rowResidual F a w) =
      16 * dotI a a - (n : Int) * F.length := by
  let z := rowResidual F a w
  let b := rowSum F w
  have hz : dotI b z = 0 := by
    rw [dotI_rowSum_left]
    exact sumListInt_map_zero F _ fun _ hx => by
      rw [hF.residual_orth hn hm hpair hx, Int.mul_zero]
  have hsum : smulInt 4 a = addInt z b := by
    funext i
    simp [addInt, z, rowResidual, subInt, b]
  have h := congrArg (fun y => dotI y y) hsum
  change dotI (smulInt 4 a) (smulInt 4 a) = dotI (addInt z b) (addInt z b) at h
  rw [dotI_smul_left, dotI_smul_right, dotI_add_left, dotI_add_right, dotI_add_right,
    dotI_comm z b, hz, hF.rowSum_sign_sq (by omega) hw] at h
  change dotI z z = _
  omega

theorem residual_parity (hF : IsPartialHadamard F) (a : IntVec n)
    (hw : ∀ x ∈ F, w x = 1 ∨ w x = -1) (i : Fin n) :
    rowResidual F a w i % 2 = (F.length : Int) % 2 := by
  have h := RowProduct.rowSum_mod_four hF.sign hw i
  have hp := RowProduct.sign_mul (RowProduct.sign_weight_prod hw) (RowProduct.sign hF.sign i)
  unfold rowResidual subInt smulInt
  omega

/-- The gap `n - 8d - |F|` equals the squared norm of the orthogonal
remainder in the scaled pairing, for any family of orthogonal signs. -/
theorem shortest_residual (hF : IsPartialHadamard F) (hn : n = 4*m)
    (hm : 3 ≤ m) (hodd : m%2=1) (hE : E.IsCode) (hmem : ∀ x ∈ F, x ∈ E)
    (ha : E.IsOddLift a) (hmu : dotI a a = E.mu) :
    ∃ w : IntVec n → Int, (∀ x ∈ F, w x = 1 ∨ w x = -1) ∧
      (∀ x ∈ F, dotI x a = m * w x) ∧
      rowResidual F a w ∈ E ∧
      (∀ x ∈ F, dotI x (rowResidual F a w) = 0) ∧
      (∀ i, rowResidual F a w i % 2 = (F.length : Int) % 2) ∧
      dotI (rowResidual F a w) (rowResidual F a w) =
        n * ((n : Int) - 8*E.d - F.length) := by
  let w := fun x => if dotI x a = m then (1 : Int) else -1
  have hw : ∀ x ∈ F, w x = 1 ∨ w x = -1 := fun x _ => by unfold w; split <;> simp
  have hmin : ∀ b, E.IsOddLift b → dotI a a ≤ dotI b b := by
    rw [hmu]
    exact (E.mu_spec hn hm hodd).2
  have hpair : ∀ x ∈ F, dotI x a = m * w x := by
    intro x hx
    have := ha.shortest_pairing hn (by omega) hE.isIsotropic hmin (hF.sign x hx) (hmem x hx)
    unfold w
    split <;> simp <;> omega
  refine ⟨w, hw, hpair, E.sub_mem (E.smul_mem 4 ha.1) (rowSum_mem hmem w),
    fun _ hx => hF.residual_orth hn (by omega) hpair hx, hF.residual_parity a hw, ?_⟩
  rw [hF.residual_sq hn (by omega) hw hpair, hmu]
  have := hE.scaled_mu_eq hn hm hodd
  rw [show (n : Int) = 4*m by omega] at this ⊢
  grind

/-- Any orthogonal signs in the same code, counted or not, satisfy the
same cardinality bound. -/
theorem length_add_deficit_le (hF : IsPartialHadamard F) (hn : n = 4*m)
    (hm : 3 ≤ m) (hodd : m%2=1) (hE : E.IsCode) (hmem : ∀ x ∈ F, x ∈ E) :
    F.length + 8*E.d ≤ n := by
  obtain ⟨a, ha, hmu⟩ := (E.mu_spec hn hm hodd).1
  obtain ⟨w, _, _, _, _, _, hz⟩ := hF.shortest_residual hn hm hodd hE hmem ha hmu
  have hnonneg : 0 ≤ dotI (rowResidual F a w) (rowResidual F a w) := by
    rw [dotI_std]; exact (IntLattice.stdLattice n).normI_nonneg _
  rw [hz] at hnonneg
  have := Int.le_of_mul_le_mul_left (show (n : Int) * 0 ≤ n * ((n : Int) - 8*E.d - F.length) by
    rw [Int.mul_zero]; exact hnonneg) (by omega)
  omega

end IsPartialHadamard
end FJ.Combinatorics.PartialHadamards
