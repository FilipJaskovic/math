import FJ.Combinatorics.PartialHadamards.EvenBasic

/-!
# Unimodularity at arbitrary modulus

In testing the dual, the half-differences force constant parity.
The remaining module test is made on twice a zero-sum representative of
each residue class, so it needs no division by two in the residue ring.
-/

namespace FJ.Combinatorics.PartialHadamards

open FJ.Lattices.LongShadows Classical

variable {m n r : Nat} {E : ModCode m n} {U : IntLattice r} {x y : IntVec n}

namespace ModCode

theorem DA_subgroup (E : ModCode m n) : IsIntSubgroup E.DA where
  zero_mem := ⟨E.zero_mem, by rw [sumFinInt_zero (zeroInt n) (fun _ => rfl)]; exact Int.dvd_zero _⟩
  add_mem := by
    intro x y hx hy
    refine ⟨E.add_mem hx.1 hy.1, ?_⟩
    unfold addInt
    rw [sumFinInt_add]
    exact Int.dvd_add hx.2 hy.2
  neg_mem := by
    intro x hx
    refine ⟨E.neg_mem hx.1, ?_⟩
    unfold negInt
    rw [sumFinInt_neg, Int.dvd_neg]
    exact hx.2

theorem twice_mem_LA (hx : E.DA x) : E.LA (smulInt 2 x) :=
  ⟨0, x, hx, by funext i; simp [addInt, smulInt]⟩

theorem LA_subgroup (E : ModCode m n) : IsIntSubgroup E.LA where
  zero_mem := ⟨0, _, E.DA_subgroup.zero_mem, by funext i; simp [addInt, smulInt, zeroInt]⟩
  add_mem := by
    rintro _ _ ⟨a, x, hx, rfl⟩ ⟨b, y, hy, rfl⟩
    refine ⟨a+b, _, E.DA_subgroup.add_mem hx hy, ?_⟩
    funext i
    simp only [addInt, smulInt, ones]
    omega
  neg_mem := by
    rintro _ ⟨a, x, hx, rfl⟩
    refine ⟨-a, _, E.DA_subgroup.neg_mem hx, ?_⟩
    funext i
    simp only [negInt, addInt, smulInt, ones]
    omega

theorem ones_mem_LA (E : ModCode m n) : E.LA (ones n) :=
  ⟨1, _, E.DA_subgroup.zero_mem, by funext i; simp [addInt, smulInt, zeroInt]⟩

theorem multiple_mem_LA (E : ModCode m n) (hn : n = 4*m) (x : IntVec n) :
    E.LA (smulInt (n : Int) x) := by
  have he : (n : Int) = 4*m := by omega
  rw [show smulInt (n : Int) x = smulInt 2 (smulInt 2 (smulInt (m : Int) x)) by
    funext i; simp only [smulInt, he]; grind]
  apply twice_mem_LA
  refine ⟨E.smul_mem _ (E.multiple_mem _), ?_⟩
  unfold smulInt
  rw [sumFinInt_mul_left, sumFinInt_mul_left, ← Int.mul_assoc]
  exact Int.dvd_mul_right _ _

theorem halfDiff_mem_LA (E : ModCode m n) (i j : Fin n) : E.LA (halfDiff m i j) := by
  rw [show halfDiff m i j = smulInt 2 (smulInt (m : Int) (subInt (unitInt i) (unitInt j))) by
    funext k; simp only [halfDiff, smulInt, Int.mul_assoc]]
  apply twice_mem_LA
  refine ⟨E.multiple_mem _, ?_⟩
  unfold smulInt subInt
  rw [sumFinInt_mul_left, sumFinInt_sub, sum_unit, sum_unit, Int.sub_self, Int.mul_zero]
  exact Int.dvd_zero _

theorem LA_sum (hn : n = 4*m) (hx : E.LA x) : (n : Int) ∣ sumFinInt x := by
  obtain ⟨c, a, ha, rfl⟩ := hx
  obtain ⟨k, hk⟩ := ha.2
  refine ⟨c+k, ?_⟩
  unfold addInt smulInt
  rw [sumFinInt_add, sumFinInt_mul_left, sumFinInt_mul_left, sum_ones, hk,
    show (n : Int) = 4*m by omega]
  grind

namespace IsAdmissible

theorem LA_integral (hE : E.IsAdmissible) (hn : n = 4*m)
    (hx : E.LA x) (hy : E.LA y) : (n : Int) ∣ dotI x y := by
  obtain ⟨k, hk⟩ := LA_sum hn hy
  obtain ⟨c, a, ha, hxa⟩ := hx
  obtain ⟨d, b, hb, hyb⟩ := hy
  obtain ⟨l, hl⟩ := ha.2
  obtain ⟨t, ht⟩ := hE.code.orth ha.1 hb.1
  refine ⟨c*k + d*l + t, ?_⟩
  rw [hxa, dotI_add_left, dotI_smul_left, dotI_ones_left, hk, dotI_smul_left, hyb,
    dotI_add_right, dotI_smul_right, dotI_ones_right, hl, dotI_smul_right, ht,
    show (n : Int) = 4*m by omega]
  grind

theorem norm_parity (hE : E.IsAdmissible) (hn : n = 4*m) (hm : 0 < m)
    (hx : E.LA x) {t : Int} (ht : dotI x x = n*t) (i : Fin n) : t%2 = x i%2 := by
  obtain ⟨c, a, ha, hxa⟩ := hx
  obtain ⟨k, hk⟩ := ha.2
  obtain ⟨l, hl⟩ := hE.normOnD ha
  have hnorm : t = c*c + 2*(c*k+l) := by
    apply Int.eq_of_mul_eq_mul_left (show (n : Int) ≠ 0 by omega)
    rw [← ht, hxa]
    simp only [dotI_add_left, dotI_add_right, dotI_smul_left, dotI_smul_right]
    simp only [dotI_ones_left, dotI_ones_right, sum_ones, hk, hl,
      show (n : Int) = 4*m by omega]
    grind
  have hsq : c*c%2 = c%2 := by
    rw [Int.mul_emod]
    rcases show c%2 = 0 ∨ c%2 = 1 by omega with h | h <;> rw [h] <;> decide
  rw [hnorm, hxa]
  simp only [addInt, smulInt, ones]
  omega

theorem mem_LA_of_pairings (hE : E.IsAdmissible) (hn : n = 4*m) (hm : 0 < m)
    (hp : ∀ y, E.LA y → (n : Int) ∣ dotI x y) : E.LA x := by
  have he : (n : Int) = 4*m := by omega
  let i : Fin n := ⟨0, by omega⟩
  let c := x i
  let a : IntVec n := fun j => (x j - c) / 2
  have hxa : x = addInt (smulInt c (ones n)) (smulInt 2 a) := by
    funext j
    obtain ⟨k, hk⟩ := hp _ (E.halfDiff_mem_LA j i)
    rw [halfDiff, dotI_smul_right, dotI_sub_right, dotI_unit_right, dotI_unit_right, he] at hk
    have h : x j - x i = 2*k := by
      apply Int.eq_of_mul_eq_mul_left (show (2*m : Int) ≠ 0 by omega)
      rw [hk]
      grind
    simp only [addInt, smulInt, ones, a, c]
    omega
  refine ⟨c, a, ⟨hE.code.mem_iff.mpr ?_, ?_⟩, hxa⟩
  · intro y hy
    obtain ⟨k, hk⟩ := hE.code.sum_dvd hy
    let d := subInt y (smulInt k (smulInt (m : Int) (unitInt i)))
    have hd : sumFinInt d = 0 := by
      unfold d subInt smulInt
      rw [sumFinInt_sub, sumFinInt_mul_left, sumFinInt_mul_left, sum_unit, hk]
      grind
    have hD : E.DA d :=
      ⟨E.sub_mem hy (E.smul_mem k (E.multiple_mem _)), hd ▸ Int.dvd_zero _⟩
    obtain ⟨t, ht⟩ := hp _ (twice_mem_LA hD)
    rw [hxa, dotI_smul_right, dotI_add_left, dotI_smul_left, dotI_smul_left,
      dotI_ones_left, hd, he] at ht
    unfold d at ht
    rw [dotI_sub_right, dotI_smul_right, dotI_smul_right, dotI_unit_right] at ht
    exact ⟨t + k*a i, by grind⟩
  · obtain ⟨k, hk⟩ := hp _ E.ones_mem_LA
    rw [dotI_ones_right, hxa] at hk
    unfold addInt smulInt at hk
    rw [sumFinInt_add, sumFinInt_mul_left, sumFinInt_mul_left, sum_ones, he] at hk
    exact ⟨k-c, by grind⟩

theorem exists_lattice (hE : E.IsAdmissible) (hn : n = 4*m) (hm : 0 < m) :
    ∃ U : IntLattice n, Nonempty (ScaledModel E.LA U) := by
  obtain ⟨r, V, M, hr, b, hb⟩ :=
    ScaledModel.exists_model E.LA_subgroup (by omega) (hE.LA_integral hn)
  have hrn : r = n := by
    apply int_basis_full_rank (b := b) hr
    refine ⟨n, by omega, fun v => ?_⟩
    obtain ⟨u, hu⟩ := M.onto (E.multiple_mem_LA hn v)
    exact ⟨u, hu.symm.trans (hb u)⟩
  subst r
  exact ⟨V, ⟨M⟩⟩

noncomputable def lattice (hE : E.IsAdmissible) (hn : n = 4*m) (hm : 0 < m) :
    IntLattice n := choose (hE.exists_lattice hn hm)

noncomputable def model (hE : E.IsAdmissible) (hn : n = 4*m) (hm : 0 < m) :
    ScaledModel E.LA (hE.lattice hn hm) :=
  choice (choose_spec (hE.exists_lattice hn hm))

end IsAdmissible
end ModCode

namespace ScaledModel

variable (M : ScaledModel E.LA U)

/-- Coordinates in the dual are integral by testing on the vectors `n eᵢ`.
Their pairings with all vectors of the model are then ordinary dot products. -/
theorem dual_vectorA (hn : n = 4*m) (a : IntVec r) :
    ∃ x : IntVec n, ∀ v, dotI x (M.vec v) = (n : Int) * dotI a v := by
  let f := fun i : Fin n => choose (M.onto (E.multiple_mem_LA hn (unitInt i)))
  have hf (i : Fin n) : M.vec (f i) = smulInt (n : Int) (unitInt i) :=
    choose_spec (M.onto (E.multiple_mem_LA hn (unitInt i)))
  have hexp (v : IntVec r) : linCombInt (M.vec v) f = smulInt (n : Int) v := by
    apply M.inj
    rw [M.linComb, M.smul]
    funext j
    unfold linCombInt
    rw [sumFinInt_congr (g := fun i => if i = j then (n : Int) * M.vec v i else 0)
      (fun i => by
        dsimp only
        rw [hf]
        by_cases h : i = j
        · subst i; simp [unitInt, smulInt, Int.mul_comm]
        · simp [unitInt, smulInt, h, Ne.symm h]), sumFinInt_single]
    rfl
  refine ⟨fun i => dotI a (f i), fun v => ?_⟩
  rw [← dotI_smul_right, ← hexp, dotI_linComb_right]
  exact sumFinInt_congr fun _ => Int.mul_comm _ _

theorem unimodularA (M : ScaledModel E.LA U) (hE : E.IsAdmissible) (hn : n = 4*m) (hm : 0 < m) :
    U.IsUnimodular := by
  intro y hy
  obtain ⟨a, rfl⟩ := (U.dualMem_iff_exists_dualOfInt y).mp hy
  obtain ⟨x, hx⟩ := M.dual_vectorA hn a
  have hxL : E.LA x := by
    apply hE.mem_LA_of_pairings hn hm
    intro z hz
    obtain ⟨v, rfl⟩ := M.onto hz
    exact ⟨_, hx v⟩
  obtain ⟨u, hu⟩ := M.onto hxL
  have hpair (v : IntVec r) : dotI a v = U.dotI u v := by
    apply Int.eq_of_mul_eq_mul_left (show (n : Int) ≠ 0 by omega)
    rw [← hx, ← M.dot, hu]
  refine ⟨u, ?_⟩
  rw [U.dual_coords_expand (U.dualOfInt a), U.dual_coords_expand (ofInt u)]
  funext k
  apply sumFinRat_congr
  intro i
  rw [U.dualOfInt_dot, U.dotQ_ofInt, ← hpair]
  rfl

end ScaledModel

theorem ModCode.IsAdmissible.lattice_unimodular (hE : E.IsAdmissible)
    (hn : n = 4*m) (hm : 0 < m) :
    (hE.lattice hn hm).IsUnimodular :=
  (hE.model hn hm).unimodularA hE hn hm

end FJ.Combinatorics.PartialHadamards
