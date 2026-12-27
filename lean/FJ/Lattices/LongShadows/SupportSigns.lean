import FJ.Lattices.LongShadows.SupportLaurent
import FJ.Lattices.LongShadows.FacesDefs
import FJ.Lattices.LongShadows.DescentFischer

/-!
# Disagreement counts and the exponent on pairs

The half difference gives integral coordinates in the selected signs. Each nonzero
coordinate contributes one disagreement, so the corrected exponent is affine in
either variable. Its parity relates the two modified ordinary signs.
-/

namespace FJ.Lattices.LongShadows.IntLattice.LeadingList

variable {n m : Nat} {L : IntLattice n} {a b w : IntVec n}
    (T : L.LeadingList a b w m) {x y : IntVec n}

def pairHalf (x y : IntVec n) : IntVec n := fun i => (x i - y i) / 2

theorem pairHalf_sub (x z : IntVec n) : pairHalf x (subInt x (smulInt 2 z)) = z := by
  funext i
  simp only [pairHalf, subInt, smulInt]
  omega

theorem pairHalf_spec (hx : x ∈ L.shortestLifts w) (hy : y ∈ L.shortestLifts w) :
    subInt x (smulInt 2 (pairHalf x y)) = y := by
  have hxy := SameMod2.trans (SameMod2.symm (L.mem_shortestLifts.mp hx).1)
    (L.mem_shortestLifts.mp hy).1
  obtain ⟨z, rfl⟩ := hxy
  rw [pairHalf_sub]

theorem pairHalf_norm (hx : x ∈ L.shortestLifts w) (hy : y ∈ L.shortestLifts w) :
    L.normNat (pairHalf x y) = L.halfDiffNorm x y := by
  have h : subInt x y = smulInt 2 (pairHalf x y) := by
    funext i
    have := congrFun (pairHalf_spec hx hy) i
    simp only [subInt] at this ⊢
    omega
  unfold halfDiffNorm normNat
  rw [h, L.normI_smul]
  congr 1
  omega

theorem pair_neg_mem (hy : y ∈ L.shortestLifts w) : negInt y ∈ L.shortestLifts w := by
  obtain ⟨hs, hn⟩ := L.mem_shortestLifts.mp hy
  exact L.mem_shortestLifts.mpr ⟨hs.neg, (L.normI_neg y).trans hn⟩

/-- The contribution to the exponent of an entire face. -/
def faceExp (z : IntVec n) : Int :=
  (L.normNat z : Int) - (ternarySupport (T.h z) : Int)

/-- The exponent `Δ(x,y)` is allowed to be negative here. -/
def pairExp (x y : IntVec n) : Int := T.faceExp (pairHalf x y)

theorem pairExp_bounds (hx : x ∈ L.shortestLifts w) (hy : y ∈ L.shortestLifts w) :
    -(L.normNat w : Int) ≤ T.pairExp x y ∧ T.pairExp x y ≤ L.normNat w := by
  have := (L.halfDiff_add_halfSum hx hy).1
  have := (L.sigma_parity T.hw).2
  have := T.length_eq
  have := ternarySupport_le (T.h (pairHalf x y))
  unfold pairExp faceExp
  rw [pairHalf_norm hx hy]
  omega

private theorem signs_product (hx : x ∈ L.shortestLifts w) (hy : y ∈ L.shortestLifts w)
    (i : Fin m) :
    T.s x i * T.s y i = if T.h (pairHalf x y) i != 0 then -1 else 1 := by
  have hdiff : L.dotI (T.p i) x - 2 * T.h (pairHalf x y) i = L.dotI (T.p i) y := by
    have he := congrArg (L.dotI (T.p i)) (pairHalf_spec hx hy)
    rw [L.dotI_sub_right, L.dotI_smul_right] at he
    exact he
  rw [T.s_eq_dotI hx, T.s_eq_dotI hy]
  rcases (T.p_first i).sign T.ha hx with h₁ | h₁ <;>
    rcases (T.p_first i).sign T.ha hy with h₂ | h₂ <;>
      rw [h₁, h₂] <;> split <;> first | omega | grind

private theorem signs_sum (hx : x ∈ L.shortestLifts w) (hy : y ∈ L.shortestLifts w)
    (I : List (Fin m)) :
    sumListRat (I.map fun i => T.s x i * T.s y i) =
    (I.length : Rat) - 2 * ((I.filter fun i => T.h (pairHalf x y) i != 0).length : Rat) := by
  induction I with
  | nil => simp; grind
  | cons i I ih =>
    simp only [List.map_cons, sumListRat_cons, ih, T.signs_product hx hy i, List.filter_cons]
    split <;> simp only [List.length_cons, Rat.natCast_add, Rat.natCast_ofNat] <;> grind

/-- On a sublist of coordinates the product records the parity of the disagreements. -/
theorem signs_prod (hx : x ∈ L.shortestLifts w) (hy : y ∈ L.shortestLifts w)
    (I : List (Fin m)) :
    I.foldr (fun i r => T.s x i * r) 1 * I.foldr (fun i r => T.s y i * r) 1 =
    (-1 : Rat) ^ (I.filter fun i => T.h (pairHalf x y) i != 0).length := by
  induction I with
  | nil => simp
  | cons i I ih =>
    simp only [List.foldr_cons, List.filter_cons]
    have h := T.signs_product hx hy i
    split <;> simp_all only [List.length_cons, Rat.pow_succ, if_true] <;> grind

/-- The affine formula for `2Δ`, valid without any lower bound on `Δ`. -/
theorem pairExp_formula (hx : x ∈ L.shortestLifts w) (hy : y ∈ L.shortestLifts w) :
    2 * (T.pairExp x y : Rat) =
      (L.normNat w : Rat) - (m : Rat) - L.dotQ (ofInt x) (ofInt y) +
        sumFinRat (fun i => T.s x i * T.s y i) := by
  obtain ⟨hs, hd, _⟩ := L.halfDiff_add_halfSum hx hy
  have hdot : L.dotI x y = (L.normNat w : Int) - 2 * (L.normNat (pairHalf x y) : Int) := by
    rw [pairHalf_norm hx hy]
    omega
  rw [L.dotQ_ofInt, hdot, sumFinRat, T.signs_sum hx hy, List.length_finRange]
  unfold pairExp faceExp ternarySupport
  simp only [Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_natCast, Rat.intCast_ofNat]
  grind

theorem pairExp_symm (hx : x ∈ L.shortestLifts w) (hy : y ∈ L.shortestLifts w) :
    T.pairExp x y = T.pairExp y x := by
  have h := T.pairExp_formula hx hy
  have h' := T.pairExp_formula hy hx
  have hdot : L.dotQ (ofInt y) (ofInt x) = L.dotQ (ofInt x) (ofInt y) := L.bilin.dot_comm _ _
  rw [hdot, sumFinRat_congr (fun i => Rat.mul_comm (T.s y i) (T.s x i))] at h'
  apply Rat.intCast_inj.mp
  grind

theorem s_neg (x : IntVec n) (i : Fin m) : T.s (negInt x) i = -T.s x i := by
  rw [s, ofInt_neg]
  exact L.bilin.dot_neg_right _ _

/-- Negating the second lift reflects all exponents about the loss. -/
theorem pairExp_neg (hx : x ∈ L.shortestLifts w) (hy : y ∈ L.shortestLifts w) :
    T.pairExp x (negInt y) = ((2 * L.loss w : Nat) : Int) - T.pairExp x y := by
  have h := T.pairExp_formula hx hy
  have h' := T.pairExp_formula hx (pair_neg_mem hy)
  have he : 2 * L.loss w + m = L.normNat w := T.length_eq ▸ (L.sigma_parity T.hw).2
  have hdot : L.dotQ (ofInt x) (ofInt (negInt y)) = -L.dotQ (ofInt x) (ofInt y) := by
    rw [ofInt_neg]
    exact L.bilin.dot_neg_right _ _
  rw [hdot] at h'
  simp only [T.s_neg, Rat.mul_neg, sumFinRat_neg] at h'
  apply Rat.intCast_inj.mp
  rw [Rat.intCast_sub, Rat.intCast_natCast]
  rw [← he, Rat.natCast_add] at h h'
  grind

/-- For fixed `x` the exponent is represented by a degree-one polynomial in `y`. -/
theorem pairExp_affine (hx : x ∈ L.shortestLifts w) :
    ∃ f : RatVec n → Rat, PolyFun n 1 f ∧
      ∀ y ∈ L.shortestLifts w, f (ofInt y) = (T.pairExp x y : Rat) := by
  refine ⟨fun v => (1 / 2 : Rat) * (((L.normNat w : Rat) - (m : Rat)) - L.dotQ v (ofInt x) +
      sumFinRat (fun i => T.s x i * L.dotQ v (T.f i))), ?_, ?_⟩
  · exact PolyFun.smul _ (PolyFun.add
      (PolyFun.sub (PolyFun.const _ _) (PolyFun.dot_form L.bilin _))
      (PolyFun.finSum (fun i v => T.s x i * L.dotQ v (T.f i))
        fun i => PolyFun.smul _ (PolyFun.dot_form L.bilin (T.f i))))
  · intro y hy
    have hdot : L.dotQ (ofInt y) (ofInt x) = L.dotQ (ofInt x) (ofInt y) := L.bilin.dot_comm _ _
    have hs : ∀ i, L.dotQ (ofInt y) (T.f i) = T.s y i := fun i => L.bilin.dot_comm _ _
    simp only [hdot, hs, ← T.pairExp_formula hx hy, ← Rat.mul_assoc]
    rw [show (1 / 2 : Rat) * 2 = 1 from rat_div_mul_cancel (by decide), Rat.one_mul]

theorem pairExp_parity (hx : x ∈ L.shortestLifts w) (hy : y ∈ L.shortestLifts w) :
    PairLaurent.parity (T.pairExp x y) = T.eps x * T.eps y := by
  unfold pairExp faceExp eps finProdRat ternarySupport
  rw [PairLaurent.parity_sub, pairHalf_norm hx hy, (L.halfDiff_add_halfSum hx hy).2.2,
      ← T.signs_prod hx hy, List.foldr_map, List.foldr_map]
  grind

end FJ.Lattices.LongShadows.IntLattice.LeadingList
