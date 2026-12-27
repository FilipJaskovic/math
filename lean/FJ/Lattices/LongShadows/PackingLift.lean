import FJ.Lattices.LongShadows.PackingFaces

/-!
# Lifting signed moments through the projection

It suffices to lift a pure power in the span of the projected class.
This avoids choosing extensions of the coordinate functions, even if
the projected ambient lattice still contains removed unit directions.
-/

namespace FJ.Lattices.LongShadows.IntLattice.LeadingList.Bulk

open Classical FJ.BinaryShadows Circuits

variable {m n : Nat} {L : IntLattice n} {a b w : IntVec n}
  {T : L.LeadingList a b w m} {P : List (Fin m)}

noncomputable def moment (L : IntLattice n) (z : IntVec n) (ξ : SignChar n) (v : RatVec n) (k : Nat) : Rat :=
  sumListRat ((L.shortestLifts z).map fun x => L.twistedSign ξ z x * (L.dotQ (ofInt x) v) ^ k)

theorem power_poly (L : IntLattice n) (v : RatVec n) (k : Nat) :
    PolyFun n k (fun x => (L.dotQ x v) ^ k) := by
  have hp := PolyFun.pow (PolyFun.dot_form L.bilin v) k
  rw [Nat.mul_one] at hp
  exact hp

theorem moment_vanish {z : IntVec n} (hz : L.IsShortest z) {ξ : SignChar n}
    (v : RatVec n) {k : Nat} (hk : k < L.twistedOrder ξ z) : moment L z ξ v k = 0 :=
  L.twistedOrder_vanishes hz ξ hk (power_poly L v k)

/-- Polarization gives a witness in the span of the projected lifts. -/
theorem witness {z : IntVec n} (hz : L.IsShortest z) (ξ : SignChar n) :
    ∃ v, L.U z v ∧ moment L z ξ v (L.twistedOrder ξ z) ≠ 0 := by
  obtain ⟨f, hf, hne⟩ := L.exists_twistedOrder_witness hz ξ
  apply Classical.byContradiction
  intro h
  let μ : RatVec n → Rat := fun x => L.twistedSign ξ z (fun i => (x i).num)
  have hv : VanishesUpTo ((L.shortestLifts z).map ofInt) μ (L.twistedOrder ξ z + 1) := by
    apply (vanishesUpTo_iff_pow_dot L.bilin _ _ _).mpr
    intro k hk v
    rw [List.map_map]
    change moment L z ξ v k = 0
    by_cases hlt : k < L.twistedOrder ξ z
    · exact moment_vanish hz v hlt
    rw [show k = L.twistedOrder ξ z from by omega]
    apply Classical.byContradiction
    intro hn
    apply h
    refine ⟨L.projU z v, L.projU_mem _ _, ?_⟩
    intro h0
    apply hn
    refine Eq.trans (sumListRat_map_congr _ ?_) h0
    intro x hx
    rw [L.dotQ_comm (ofInt x) (L.projU z v), L.projU_dot v (L.U_of_lift hx), L.dotQ_comm v]
  have h0 := hv _ (Nat.lt_succ_self _) f hf
  rw [List.map_map] at h0
  exact hne h0

variable {D : Bulk T P} {y Z : IntVec D.r} {p z : IntVec n}
  {c d : Word m} {q : RatVec D.r} {ws : List Nat}

namespace Face

variable (C : D.Face Z z)
include C

theorem perp_U (hq : D.M.U Z q) : Perp T P (D.emb q) := by
  apply hq (fun u => Perp T P (D.emb u))
  · constructor
    · intro i _
      have he : D.emb (zeroRat D.r) = zeroRat n := by
        have h := D.emb_smul 0 (zeroRat D.r)
        have hz : smulRat 0 (zeroRat D.r) = zeroRat D.r := by funext l; simp [zeroRat, smulRat]
        rw [hz] at h
        exact h.trans (by funext l; simp [zeroRat, smulRat])
      rw [he]
      exact L.bilin.dot_zero_left _
    · intro u v hu hv i hi
      rw [D.emb_add, L.dotQ_add_left, hu i hi, hv i hi, Rat.add_zero]
    · intro t u hu i hi
      rw [D.emb_smul, L.dotQ_smul_left, hu i hi, Rat.mul_zero]
  · intro x hx i hi
    obtain ⟨⟨t, rfl⟩, hn⟩ := D.M.mem_shortestLifts.mp hx
    have ht := C.perp (D.M.part_to_lift_iff.mpr hn)
    rw [ofInt_sub, ofInt_smul, D.emb_sub, D.emb_smul, L.dotQ_sub_left,
      C.orth i hi, L.dotQ_smul_left, ht i hi, Rat.mul_zero, Rat.sub_self]

theorem dot_lift (hq : D.M.U Z q) (hd : On P d) (he : D.Restores y d p) :
    L.dotQ (ofInt (subInt z (smulInt 2 p))) (D.emb q) =
      D.M.dotQ (ofInt (subInt Z (smulInt 2 y))) q := by
  have h := C.perp_U hq
  rw [ofInt_sub, ofInt_sub, ofInt_smul, ofInt_smul, L.dotQ_sub_left, L.dotQ_smul_left,
    D.M.dotQ_sub_left, D.M.dotQ_smul_left, ← C.ref, he, L.dotQ_add_left, L.dotQ_add_left,
    h.dot_F (flag_on _), h.dot_F hd, D.emb_dot, D.emb_dot, Rat.add_zero, Rat.add_zero]

theorem signed_factor (hc : Functional T.H P c) (hy : D.M.IsPart Z y)
    (hd : On P d) (he : D.Restores y d p) (ws : List Nat) :
    L.ordinarySign z (subInt z (smulInt 2 p)) *
      (retain T P c (ofInt (subInt z (smulInt 2 p))) * kill T P ws (ofInt (subInt z (smulInt 2 p)))) =
    D.M.twistedSign (D.twist hc) Z (subInt Z (smulInt 2 y)) := by
  have hp := (C.part_iff he (C.perp hy) hd).mpr hy
  have hw : maskWeight T P (ofInt (subInt z (smulInt 2 p))) = 0 := by
    rw [maskWeight_value C.hasOnes (C.allowed p hp), (he.whole (C.perp hy)).mask_zero, weight_zero]
    rfl
  have hs : ∀ i ∈ P, L.dotQ (T.f i) (ofInt (subInt z (smulInt 2 p))) = (bsign (d i) : Rat) := by
    intro i hi
    rw [C.hasOnes.coord p hi, he.coord (C.perp hy) hi]
    cases h : d i <;> simp [bits, bsign, h] <;> grind
  rw [kill_eq_one hw, Rat.mul_one, L.ordinarySign_part, D.M.twistedSign_part,
    he.normNat (C.perp hy) hd, rat_pow_add_exp, Rat.mul_assoc, retain_sign D.nodup hc.1 hd hs,
    D.twist_eval hc y hd ⟨p, he⟩]

/-- Twisted sum after projection, including the exact lifting multiplicity. -/
theorem lift_moment (hc : Functional T.H P c) (hb : MaskBound T P z c ws)
    (hq : D.M.U Z q) (k : Nat) :
    (card (kernel T P) : Rat) * moment D.M Z (D.twist hc) q k =
      sumListRat ((L.shortestLifts z).map fun x => L.ordinarySign z x *
        (retain T P c (ofInt x) * kill T P ws (ofInt x) * (L.dotQ (ofInt x) (D.emb q)) ^ k)) := by
  unfold moment
  rw [D.M.layer_sum_parts, L.layer_sum_parts]
  apply C.sum_parts
  · intro y hy d hd p he
    rw [C.dot_lift hq hd he, ← Rat.mul_assoc, C.signed_factor hc hy hd he]
  · intro p hp hbad
    rw [select_zero C.hasOnes hp (C.allowed p hp) hb hbad, Rat.zero_mul, Rat.mul_zero]

theorem order (hc : Functional T.H P c) (hb : MaskBound T P z c ws) :
    L.sigma z ≤ (positives P c).length + 2 * ws.length + D.M.twistedOrder (D.twist hc) Z := by
  obtain ⟨q, hq, hn⟩ := witness C.short (D.twist hc)
  have hp := PolyFun.mul (PolyFun.mul (retain_poly T P c) (kill_poly T P ws))
    (power_poly L (D.emb q) (D.M.twistedOrder (D.twist hc) Z))
  apply L.twistedOrder_le_of_nonzero C.old (SignChar.trivial n) hp
  intro h0
  have h := C.lift_moment hc hb hq (D.M.twistedOrder (D.twist hc) Z)
  apply hn
  apply (Rat.mul_eq_zero.mp (h.trans ?_)).resolve_left D.kernel_card_ne
  simpa only [twistedSign, SignChar.trivial, Rat.intCast_one, Rat.mul_one] using h0

theorem deficit (hc : Functional T.H P c) (hb : MaskBound T P z c ws) :
    D.M.twistedDeficit (D.twist hc) Z + weight c ≤ 2 * L.loss z + 2 * ws.length := by
  have := C.order hc hb
  have := C.norm
  have := D.M.twistedOrder_le_norm C.short (D.twist hc)
  have := positives_length D.nodup hc.1
  have := (L.sigma_parity C.old).2
  unfold twistedDeficit
  omega

end Face

end FJ.Lattices.LongShadows.IntLattice.LeadingList.Bulk
