import FJ.Combinatorics.PartialHadamards.SlicesValues

/-!
# At most two column values

On a fixed outside column the finite coordinates of a lift are
determined by a single sign. The weighted relation from a common
balanced row then produces the sign factorization.
-/
namespace FJ.Combinatorics.PartialHadamards.Slices

open FJ.Lattices.LongShadows OuterDesign.Separation

variable {N u c : Nat} {D : OuterDesign 27 u N} {δ x : IntVec (N*27)}
  {B : Fin N → ModCode 7 28} {P : Fin N → Prop}

private theorem dvd_of_sign {a b : Nat} {x : Int} (hc : 0 < c)
    (hs : Sign c (a * x)) (hd : (c : Int) ∣ b * x) : a ∣ b := by
  obtain ⟨l, hl⟩ := hd
  apply Int.natCast_dvd_natCast.mp
  have hc' : (c : Int) ≠ 0 := by omega
  have hh : (b : Int) * (a * x) = a * (c * l) := by rw [← hl]; ac_rfl
  rcases hs with hs | hs
  · rw [hs] at hh
    exact ⟨l, Int.eq_of_mul_eq_mul_left hc' (by grind)⟩
  · rw [hs] at hh
    exact ⟨-l, Int.eq_of_mul_eq_mul_left hc' (by grind)⟩

private theorem scale_dvd {r : Nat} {w : IntVec N} (hc : 0 < c) (hu : 0 < u) (hr : 0 < r)
    (hw : ∃ i, w i ≠ 0)
    (ht : ∀ j, Complement c (r * linCombInt w D.X j) (linCombInt w D.Y j)) :
    r ∣ 27*u := by
  have hex : ∃ j, Sign c (r * linCombInt w D.X j) := by
    apply Classical.byContradiction
    intro hn
    obtain ⟨i, hi⟩ := hw
    have hz : ∀ j, (r : Int) * linCombInt w D.X j = 0 := by
      intro j
      exact (ht j).left.resolve_right fun h => hn ⟨j, h⟩
    have he : dotI (linCombInt w D.X) (D.X i) = 0 :=
      sumFinInt_zero _ fun j => by
        rw [(Int.mul_eq_zero.mp (hz j)).resolve_left (by omega), Int.zero_mul]
    rw [dot_comb_X] at he
    exact hi ((Int.mul_eq_zero.mp he).resolve_left (by omega))
  obtain ⟨j, hj⟩ := hex
  apply dvd_of_sign hc hj
  rw [linCombInt, ← sumFinInt_mul_left]
  apply sum_dvd
  intro i
  rw [← Int.mul_assoc]
  exact Int.dvd_mul_of_dvd_left (integral_of_ternary (fun k => (ht k).right) i)

private theorem factor_of_column (R : D.Lift δ B x c)
    (hcomp : ∀ i, ¬P i → (B i).t = 28)
    (hy : ∃ y : IntVec 28, y 0 = 1 ∧ sumFinInt y = 0 ∧ ∀ i, P i → IsRow (B i) y)
    (j : Fin N) (hx : linCombInt R.gamma D.X j = 0)
    (he : ∀ z z', R.slice z j = R.slice z' j → R.g z = R.g z') :
    Nonempty (Factor R P) := by
  obtain ⟨e, hs, hpos, p, m, hp, hm, hv⟩ := signed_values R hcomp hy j hx he
  let w := R.g p
  let r := (sumFinInt e).toNat
  have hr : sumFinInt e = (r : Int) := by unfold r; omega
  have hpos' : 0 < r := by omega
  have hg : R.gamma = smulInt r w := by
    funext i
    rw [R.gamma_sum, sumFinInt_congr (fun z => congrFun (hv z) i)]
    simp only [smulInt, sumFinInt_mul_right, hr, w]
  have hw : ∃ i, w i ≠ 0 := by
    apply Classical.byContradiction
    intro hn
    have hz : linCombInt w D.Y j = 0 := sumFinInt_zero _ fun i => by
      rw [show w i = 0 from Classical.byContradiction fun h => hn ⟨i, h⟩, Int.zero_mul]
    have h := congrFun (R.coordinates p) j
    rw [addInt, hx, Int.zero_add, smulInt] at h
    exact (Sign.mul (R.slice_sign p j) c).ne R.hc (h.symm.trans hz)
  have hc (k) : Complement c (r * linCombInt w D.X k) (linCombInt w D.Y k) := by
    have hh (z) : Sign c (r * linCombInt w D.X k + e z * linCombInt w D.Y k) := by
      have h := congrFun (R.coordinates z) k
      rw [addInt, hg, hv z, scale_comb, scale_comb, smulInt, smulInt, smulInt] at h
      exact h.symm ▸ Sign.mul (R.slice_sign z k) c
    apply Complement.of_signs
    · simpa only [hp, Int.one_mul] using hh p
    · have h := hh m
      rw [hm, Int.neg_mul, Int.one_mul, ← Int.sub_eq_add_neg] at h
      exact h
  have hodd := sign_odd hs
  have hlt := sign_lt hs hm
  refine ⟨⟨w, ?_, hw, e, hs, r, hpos', by omega, by omega,
    scale_dvd R.hc R.hB.sizes.u_pos hpos' hw hc, hr, hv, hc⟩⟩
  intro i hi
  simp [w, OuterDesign.Lift.g, R.support hcomp i hi, zeroInt]

/-- Two values suffice whenever a ternary transform supported on the
chosen columns forces its coefficient vector to vanish. -/
theorem two {K : Fin N → SkewCore 27} {δ x : IntVec (N*27*27)}
    {B : Fin (N*27) → ModCode 7 28}
    (R : (D.growRow K).Lift δ B x c) (P : Fin (N*27) → Prop) (T : Fin 27 → Prop)
    (hcomp : ∀ i, ¬P i → (B i).t = 28)
    (hy : ∃ y : IntVec 28, y 0 = 1 ∧ sumFinInt y = 0 ∧ ∀ i, P i → IsRow (B i) y)
    (ht : ∃ k, ¬T k) (hs : ∀ i, P i → T (innerIndex i))
    (hcut : ∀ (d : Nat), 0 < d → ∀ v, Supported P v →
      (∀ j, Ternary d (linCombInt v (D.growRow K).Y j)) →
      (∀ j, ¬T (innerIndex j) → linCombInt v (D.growRow K).Y j = 0) →
      v = zeroInt _) : Nonempty (Factor R P) := by
  obtain ⟨k, hk⟩ := ht
  have hn : 0 < N := by
    have := R.hB.sizes.u_pos
    have := R.hB.sizes.order
    omega
  have hu : u%2 = 1 := by have := R.hB.sizes.u_odd; omega
  let j := pairIndex (⟨0, hn⟩ : Fin N) k
  have hj : ¬Over T j := by simpa [j, Over] using hk
  have hg : Supported P R.gamma := by
    intro i hi
    simp [OuterDesign.Lift.gamma, R.support hcomp i hi, zeroInt]
  apply factor_of_column R hcomp hy j (outside_X D K (hg.mono hs) hj)
  intro z z' he
  have hv : Supported P (R.half z z') := by
    intro i hi
    simp [OuterDesign.Lift.half, OuterDesign.Lift.g, R.support hcomp i hi, zeroInt]
  have hh : ∀ l, Ternary c (linCombInt (R.half z z') (D.growRow K).Y l) := by
    intro l
    rw [R.transform_half z z', smulInt]
    rcases R.delta_ternary z z' l with h | h | h <;> simp [h, Ternary, Sign]
  have hz : linCombInt (R.half z z') (D.growRow K).Y j = 0 := by
    have h := R.delta_eq z z' j
    rw [he] at h
    rw [R.transform_half z z', smulInt, show R.delta z z' j = 0 by omega, Int.mul_zero]
  have h := hcut c R.hc _ hv hh (outside_zero hu (hv.mono hs) hh hj hz)
  funext i
  have hi := R.half_eq z z' i
  rw [h, zeroInt] at hi
  omega

end FJ.Combinatorics.PartialHadamards.Slices
