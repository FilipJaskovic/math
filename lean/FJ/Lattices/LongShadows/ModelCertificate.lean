import FJ.Lattices.LongShadows.ModelLattice

/-!
# Finite membership certificates

These tests use ordinary integer coordinates r, and the doubled
coordinates t of vectors t/2. They are convenient for checking the
columns of a characteristic frame, including the Paley construction.
-/

namespace FJ.Lattices.LongShadows.IntLattice.Model

/-- All 23 mask equations and the five pairings with generators
form a finite necessary and sufficient test for membership. -/
theorem block_test (x : IntVec 23) :
    Block x ↔ ((∀ j, x j % 2 = linCombInt (fun i => x (pivot i)) row j % 2) ∧
      ∀ i, ip (gen i) x % 4 = 0) := by
  constructor
  · exact fun h => ⟨mask_formula h.1, h.2⟩
  · rintro ⟨hm, hg⟩
    refine ⟨?_, hg⟩
    intro y hy
    rw [ip_mod_congr y hm, ip_comb]
    apply sum_mod_zero
    intro i
    rw [ip_comm]
    exact mul_mod_zero _ (hy i)

/-- r is an integer coordinate column in W + 2O. -/
theorem char_of_test {r : IntVec 23} (h : Block (subInt r W)) :
    ∃ v, loc v = smulInt 2 r ∧ SameMod2 O23_W v := by
  obtain ⟨u, hu⟩ := (loc_iff _).mp h
  refine ⟨addInt O23_W (smulInt 2 u), ?_, negInt u, ?_⟩
  · rw [loc_add, O23_W_loc, loc_smul, ← hu]
    funext j
    simp only [addInt, subInt, smulInt]
    omega
  · funext j
    simp only [addInt, subInt, smulInt, negInt]
    omega

end FJ.Lattices.LongShadows.IntLattice.Model
