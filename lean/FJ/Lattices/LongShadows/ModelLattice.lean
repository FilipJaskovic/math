import FJ.Lattices.LongShadows.ModelChar

/-!
# An integral lattice for the rank-23 model

Choose an integer basis of the doubled-coordinate subgroup.  Its rank
is exactly 23 since the subgroup contains all quadrupled axes.  The
Gram matrix is the ordinary pairing of this basis divided by four.
-/

namespace FJ.Lattices.LongShadows.IntLattice

namespace Model

private theorem basis_exists :
    ∃ b : Fin 23 → IntVec 23, (∀ i, Block (b i)) ∧
      (∀ x, Block x ↔ ∃ c, x = linCombInt c b) ∧
      (∀ x y, linCombInt x b = linCombInt y b → x = y) := by
  obtain ⟨r, b, hr, hb, hs, hi⟩ := exists_int_basis 23 Block block_subgroup
  have he : r = 23 :=
    int_basis_full_rank (b := b) hr ⟨4, by decide, fun x => (hs _).mp (block_four x)⟩
  subst r
  exact ⟨b, hb, hs, hi⟩

noncomputable def basis : Fin 23 → IntVec 23 := Classical.choose basis_exists

theorem basis_mem (i : Fin 23) : Block (basis i) :=
  (Classical.choose_spec basis_exists).1 i

/-- Doubled coordinates in the orthonormal frame. -/
noncomputable def loc (x : IntVec 23) : IntVec 23 := linCombInt x basis

theorem loc_iff (t : IntVec 23) : Block t ↔ ∃ x, t = loc x :=
  (Classical.choose_spec basis_exists).2.1 t

theorem loc_inj {x y : IntVec 23} (h : loc x = loc y) : x = y :=
  (Classical.choose_spec basis_exists).2.2 _ _ h

theorem loc_mem (x : IntVec 23) : Block (loc x) :=
  (loc_iff _).mpr ⟨x, rfl⟩

theorem loc_zero : loc (zeroInt 23) = zeroInt 23 := by
  funext j
  exact sumFinInt_zero _ fun _ => Int.zero_mul _

theorem loc_add (x y : IntVec 23) : loc (addInt x y) = addInt (loc x) (loc y) := by
  funext j
  simp only [loc, linCombInt, addInt, Int.add_mul, sumFinInt_add]

theorem loc_neg (x : IntVec 23) : loc (negInt x) = negInt (loc x) := by
  funext j
  simp only [loc, linCombInt, negInt, Int.neg_mul, sumFinInt_neg]

theorem loc_smul (c : Int) (x : IntVec 23) : loc (smulInt c x) = smulInt c (loc x) := by
  funext j
  simp only [loc, linCombInt, smulInt, Int.mul_assoc, sumFinInt_mul_left]

private noncomputable def gram (i j : Fin 23) : Int := ip (basis i) (basis j) / 4

private theorem gram_entry (i j : Fin 23) : ip (basis i) (basis j) = 4 * gram i j :=
  (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero
    (block_integral (basis_mem i) (basis_mem j)))).symm

private theorem gram_dot (x y : IntVec 23) :
    ip (loc x) (loc y) = 4 * dotIntGram gram x y := by
  unfold loc dotIntGram
  rw [ip_comm, ip_comb, ← sumFinInt_mul_left]
  apply sumFinInt_congr
  intro i
  rw [ip_comm, ip_comb, ← sumFinInt_mul_left, ← sumFinInt_mul_left]
  apply sumFinInt_congr
  intro j
  rw [gram_entry]
  grind

private theorem gram_pos (x : IntVec 23) (hx : x ≠ zeroInt 23) : 0 < normIntGram gram x := by
  have hne : loc x ≠ zeroInt 23 := fun h => hx (loc_inj (h.trans loc_zero.symm))
  have hm := block_min (loc_mem x) hne
  rw [gram_dot] at hm
  unfold normIntGram
  omega

end Model

open Model

/-- The rank-23 lattice constructed in §7.  Its explicit coordinate
description is given by `loc_iff` and `O23_dot`. -/
noncomputable def O23 : IntLattice 23 where
  gram := Model.gram
  symm := fun i j => by unfold Model.gram; rw [ip_comm]
  posDef := gram_pos

theorem O23_dot (x y : IntVec 23) : ip (loc x) (loc y) = 4 * O23.dotI x y :=
  gram_dot x y

theorem O23_norm (x : IntVec 23) : ip (loc x) (loc x) = 4 * O23.normI x := O23_dot x x

theorem O23_min (v : IntVec 23) (h : v ≠ zeroInt 23) : 3 ≤ O23.normI v := by
  have hm := block_min (loc_mem v) (fun he => h (loc_inj (he.trans loc_zero.symm)))
  rw [O23_norm] at hm
  omega

theorem O23_attains_min : ∃ v, O23.normI v = 3 := by
  obtain ⟨v, hv⟩ := (loc_iff _).mp (gen_block 0)
  have hn := gen_norm 0
  rw [hv, O23_norm] at hn
  exact ⟨v, by omega⟩

theorem O23_no_units (v : IntVec 23) : ¬O23.IsUnit v := by
  intro h
  unfold IsUnit at h
  have hn : v ≠ zeroInt 23 := fun he => by
    have := (O23.normI_eq_zero_iff v).mpr he
    omega
  have := O23_min v hn
  omega

/-- The stronger form, using only vectors of norm exactly three. -/
theorem O23_generated_three (S : IntVec 23 → Prop) (hS : IsIntSubgroup S)
    (ht : ∀ v, O23.normI v = 3 → S v) : ∀ v, S v := by
  let T := fun t => ∃ v, t = loc v ∧ S v
  have hT : IsIntSubgroup T := by
    constructor
    · exact ⟨_, loc_zero.symm, hS.zero_mem⟩
    · rintro _ _ ⟨x, rfl, hx⟩ ⟨y, rfl, hy⟩
      exact ⟨_, (loc_add x y).symm, hS.add_mem hx hy⟩
    · rintro _ ⟨x, rfl, hx⟩
      exact ⟨_, (loc_neg x).symm, hS.neg_mem hx⟩
  have hall : ∀ t, Block t → T t := by
    apply block_generated_three hT
    intro t h hn
    obtain ⟨x, rfl⟩ := (loc_iff _).mp h
    rw [O23_norm] at hn
    exact ⟨x, rfl, ht _ (by omega)⟩
  intro v
  obtain ⟨x, hx, hs⟩ := hall _ (loc_mem v)
  rw [loc_inj hx]
  exact hs

theorem O23_generated : O23.GeneratedUpTo 3 := by
  intro S hS ht
  apply O23_generated_three S hS
  intro x hx
  apply ht
  have := O23.normNat_cast x
  omega

/-- Clear denominators in a dual vector. Pairings of its numerator are
multiples of the common denominator. -/
private theorem numerator_pairing {q : RatVec 23} (hq : O23.DualMem q)
    {d : Nat} {u : IntVec 23} (hu : smulRat (d : Rat) q = ofInt u) (v : IntVec 23) :
    ∃ k : Int, O23.dotI u v = (d : Int) * k := by
  obtain ⟨k, hk⟩ := hq v
  refine ⟨k, Rat.intCast_inj.mp ?_⟩
  rw [← O23.dotQ_ofInt, ← hu, Rat.intCast_mul, Rat.intCast_natCast, ← hk]
  exact O23.bilin.dot_smul_left _ _ _

/-- Duality in doubled coordinates implies unimodularity. Pair with the
quadrupled axes first, then apply the self-duality test for `Block`. -/
theorem O23_unimodular : O23.IsUnimodular := by
  intro q hq
  obtain ⟨d, u, hd, hu⟩ := clear_denoms q
  have hd0 : (d : Int) ≠ 0 := by omega
  have coord (j : Fin 23) : ∃ k : Int, loc u j = (d : Int) * k := by
    obtain ⟨v, hv⟩ := (loc_iff _).mp (block_four (unitInt j))
    obtain ⟨k, hk⟩ := numerator_pairing hq hu v
    have hh := O23_dot u v
    rw [← hv, ip_smul, ip_unit, hk] at hh
    exact ⟨k, by omega⟩
  let z : IntVec 23 := fun j => Classical.choose (coord j)
  have he : loc u = smulInt (d : Int) z := funext fun j => Classical.choose_spec (coord j)
  have hz : Block z := by
    apply (block_self_dual _).mpr
    intro t ht
    obtain ⟨v, rfl⟩ := (loc_iff t).mp ht
    obtain ⟨k, hk⟩ := numerator_pairing hq hu v
    have hh := O23_dot u v
    rw [he, ip_comm, ip_smul, hk, Int.mul_left_comm 4] at hh
    rw [Int.eq_of_mul_eq_mul_left hd0 hh]
    omega
  obtain ⟨v, hv⟩ := (loc_iff z).mp hz
  rw [hv, ← loc_smul] at he
  rw [loc_inj he, ofInt_smul, Rat.intCast_natCast] at hu
  refine ⟨v, ?_⟩
  funext j
  have hj := congrArg (fun r => (d : Rat)⁻¹ * r) (congrFun hu j)
  simp only [smulRat, ← Rat.mul_assoc, Rat.inv_mul_cancel _ (rat_natCast_ne_zero
    (show d ≠ 0 by omega)), Rat.one_mul] at hj
  exact hj

/-- The vector with doubled coordinates 2 W₀. -/
noncomputable def O23_W : IntVec 23 :=
  Classical.choose ((loc_iff _).mp ((block_double_iff _).mpr kernel_W))

theorem O23_W_loc : loc O23_W = smulInt 2 W :=
  (Classical.choose_spec ((loc_iff _).mp ((block_double_iff _).mpr kernel_W))).symm

theorem O23_W_norm : O23.normI O23_W = 15 := by
  have hn := O23_norm O23_W
  rw [O23_W_loc, ip_smul_self, W_norm] at hn
  omega

private theorem O23_W_pairing (v : IntVec 23) : ip W (loc v) = 2 * O23.dotI O23_W v := by
  have hp := O23_dot O23_W v
  rw [O23_W_loc, ip_comm, ip_smul, ip_comm] at hp
  omega

theorem O23_W_char : O23.IsCharCovector (ofInt O23_W) := by
  constructor
  · exact fun v => ⟨_, O23.dotQ_ofInt O23_W v⟩
  · intro v
    have h := block_parity (loc_mem v)
    unfold Parity at h
    rw [O23_W_pairing, O23_norm] at h
    have hd : 2 ∣ O23.dotI O23_W v - O23.normI v := Int.dvd_of_emod_eq_zero (by omega)
    obtain ⟨k, hk⟩ := hd
    refine ⟨k, ?_⟩
    rw [O23.dotQ_ofInt, ← Rat.intCast_sub, hk, Rat.intCast_mul]
    rfl

theorem O23_W_shortest : O23.IsShortest O23_W := by
  apply (O23.isShortest_iff_parts _).mpr
  intro v
  have h := block_shortest (loc_mem v)
  rw [O23_W_pairing, O23_norm] at h
  omega

private theorem char_same_mod_two {n : Nat} {L : IntLattice n} (hu : L.IsUnimodular)
    {w v : IntVec n} (hw : L.IsCharCovector (ofInt w)) (hv : L.IsCharCovector (ofInt v)) :
    SameMod2 w v := by
  let q := smulRat (1 / 2) (subRat (ofInt w) (ofInt v))
  have hd : L.DualMem q := by
    intro x
    obtain ⟨a, ha⟩ := hw.2 x
    obtain ⟨b, hb⟩ := hv.2 x
    refine ⟨a - b, ?_⟩
    change L.bilin.dot (smulRat (1 / 2) _) _ = _
    rw [L.bilin.dot_smul_left, L.bilin.dot_sub_left, Rat.intCast_sub]
    change L.bilin.dot _ _ - _ = _ at ha hb
    grind
  obtain ⟨p, hp⟩ := hu q hd
  refine ⟨p, ofInt_inj ?_⟩
  rw [ofInt_sub, ofInt_smul, ← hp]
  funext j
  simp only [q, smulRat, subRat]
  change ofInt v j = ofInt w j - 2 * (1 / 2 * (ofInt w j - ofInt v j))
  grind

theorem O23_charMin : O23.charMin = 15 := by
  apply Rat.le_antisymm
  · have h := O23.charMin_le O23_W_char
    rw [O23.normQ_ofInt, O23_W_norm] at h
    exact h
  · obtain ⟨q, hq, hmin⟩ := O23.exists_charMin_witness
    obtain ⟨v, rfl⟩ := O23_unimodular q hq.1
    have h := O23_W_shortest v (char_same_mod_two O23_unimodular O23_W_char hq)
    rw [O23_W_norm] at h
    rw [← hmin, O23.normQ_ofInt]
    exact Rat.intCast_le_intCast.mpr h

end FJ.Lattices.LongShadows.IntLattice
