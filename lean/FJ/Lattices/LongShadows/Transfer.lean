import FJ.Lattices.LongShadows.TransferAmbient

/-!
# Passing to unimodular lattices

Section 12. The embedding is a map out of the usual orthogonal power.
Its image contains every vector through the prescribed norm threshold.
Generation at that threshold therefore forces equality of the lattices.
-/

namespace FJ.Lattices.LongShadows.IntLattice

open Transfer

variable {n m N D : Nat} {L : IntLattice n} {U : IntLattice m}

/-- An isometric copy of the N-fold orthogonal power containing every
vector of norm at most D. Preservation of pairings implies additivity
and injectivity. -/
def ContainsPower (L : IntLattice n) (N : Nat) (U : IntLattice m) (D : Nat) : Prop :=
  ∃ e : IntVec (n*N) → IntVec m, PreservesDot (L.orthPow N) U e ∧
    ∀ u, U.normNat u ≤ D → ∃ v, e v = u

theorem ContainsPower.mono {d : Nat} (h : L.ContainsPower N U D) (hd : d ≤ D) :
    L.ContainsPower N U d := by
  obtain ⟨e, he, hs⟩ := h
  exact ⟨e, he, fun u hu => hs u (Nat.le_trans hu hd)⟩

theorem ContainsPower.no_units (h : L.ContainsPower N U D) (hd : 1 ≤ D)
    (hL : ∀ v, ¬L.IsUnit v) : ∀ u, ¬U.IsUnit u := by
  obtain ⟨e, he, hs⟩ := h
  intro u hu
  have hn : U.normNat u = 1 := by unfold normNat; rw [show U.normI u = 1 from hu]; rfl
  obtain ⟨v, rfl⟩ := hs u (hn ▸ hd)
  exact no_units_orthPow hL N v ((he.norm v).symm.trans hu)

/-- If the short vectors generate, the overlattice coincides with the base. -/
theorem ContainsPower.equiv_of_generated (h : L.ContainsPower N U D) (hg : U.GeneratedUpTo D) :
    LatticeEquiv (L.orthPow N) U := by
  obtain ⟨e, he, hs⟩ := h
  have onto : Function.Surjective e := hg _ he.range_subgroup hs
  exact (he.equivAt onto (zeroInt _)).equiv

theorem ContainsPower.unimodular (h : L.ContainsPower N U D) (hN : 0 < N)
    (hu : U.IsUnimodular) (hg : U.GeneratedUpTo D) : L.IsUnimodular := by
  have hm := (h.equiv_of_generated hg).isUnimodular_iff.mpr hu
  cases N with
  | zero => omega
  | succ N =>
    rw [orthPow, isUnimodular_orthSum] at hm
    exact hm.2

/-- Proposition 12.1. The transfer works for arbitrary determinant and
arbitrary integral threshold, including zero. We protect norm one as well. -/
theorem exists_distant_overlattice (L : IntLattice n) (D : Nat) :
    ∃ N : Nat, 0 < N ∧ ∃ U : IntLattice (N * n),
      U.IsUnimodular ∧ (N : Rat) * L.charMin ≤ U.charMin ∧
      ((∀ v, ¬L.IsUnit v) → ∀ v, ¬U.IsUnit v) ∧
      (U.GeneratedUpTo D → L.IsUnimodular) ∧ L.ContainsPower N U D := by
  obtain ⟨N, hN, S, hS⟩ := exists_glue L (max D 1)
  obtain ⟨U, hu, hc, e, he, hs⟩ := hS.extension.realize
  have hfull : L.ContainsPower N U (max D 1) := ⟨e, he, hs⟩
  have hshort := hfull.mono (Nat.le_max_left D 1)
  rw [charMin_orthPow, Rat.mul_comm] at hc
  refine ⟨N, hN, ?_⟩
  rw [Nat.mul_comm N n]
  exact ⟨U, hu, hc, hfull.no_units (Nat.le_max_right _ _), hshort.unimodular hN hu, hshort⟩

/-- Form used for the homogeneous bound and the equality case at threshold three. -/
theorem exists_transfer (L : IntLattice n) (hL : ∀ v, ¬L.IsUnit v) (D : Nat) :
    ∃ N : Nat, 0 < N ∧ ∃ U : IntLattice (N * n),
      U.IsUnimodular ∧ (∀ v, ¬U.IsUnit v) ∧ (N : Rat) * L.charMin ≤ U.charMin ∧
      (U.GeneratedUpTo D → L.IsUnimodular) := by
  obtain ⟨N, hN, U, hu, hc, hnu, hg, _⟩ := L.exists_distant_overlattice D
  exact ⟨N, hN, U, hu, hnu hL, hc, hg⟩

/-- Strict distance formulation, with the embedding and all its laws displayed. -/
theorem exists_distant_overlattice_rat (L : IntLattice n) (D : Rat) :
    ∃ N : Nat, 0 < N ∧ ∃ U : IntLattice (N * n),
      U.IsUnimodular ∧ (N : Rat) * L.charMin ≤ U.charMin ∧
      ∃ e : IntVec (n * N) → IntVec (N * n), Function.Injective e ∧
        (∀ x y, e (addInt x y) = addInt (e x) (e y)) ∧
        (∀ x y, U.dotI (e x) (e y) = (L.orthPow N).dotI x y) ∧
        ∀ u, (¬∃ v, e v = u) → D < (U.normI u : Rat) := by
  have hd : D ≤ (D.num.natAbs : Rat) := by
    have hz : (0 : Rat) ≤ (D.num.natAbs : Rat) := Rat.natCast_le_natCast.mpr (Nat.zero_le _)
    by_cases h : 0 ≤ D
    · have hden : (1 : Rat) ≤ D.den := Rat.natCast_le_natCast.mpr (Nat.pos_of_ne_zero D.den_nz)
      have hh := Rat.mul_le_mul_of_nonneg_left hden h
      rw [Rat.mul_one, rat_mul_den] at hh
      exact Rat.le_trans hh (Rat.intCast_le_intCast.mpr (show D.num ≤ (D.num.natAbs : Int) by omega))
    · grind
  obtain ⟨N, hN, U, hu, hc, _, _, e, he, hs⟩ := L.exists_distant_overlattice D.num.natAbs
  refine ⟨N, hN, U, hu, hc, e, he.injective, he.map_add, he, fun u h => ?_⟩
  have hlt : D.num.natAbs < U.normNat u := Nat.lt_of_not_ge (fun hle => h (hs u hle))
  rw [← U.normNat_cast, Rat.intCast_natCast]
  have hq := Rat.natCast_lt_natCast.mpr hlt
  grind

end FJ.Lattices.LongShadows.IntLattice
