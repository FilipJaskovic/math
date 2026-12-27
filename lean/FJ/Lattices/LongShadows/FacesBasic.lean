import FJ.Lattices.LongShadows.Lattice

/-!
# Ternary differences of sign patterns

The support of a half difference is the set of coordinates where the two signs differ.
We enumerate possible differences by the box of radius one.
-/
namespace FJ.Lattices.LongShadows.IntLattice

variable {m : Nat}

def IsTernary (v : IntVec m) : Prop :=
  ∀ i, -1 ≤ v i ∧ v i ≤ 1

def ternarySupport (v : IntVec m) : Nat :=
  ((List.finRange m).filter fun i => v i != 0).length

theorem IsTernary.cases {v : IntVec m} (hv : IsTernary v) (i : Fin m) :
    v i = 0 ∨ v i = 1 ∨ v i = -1 := by
  have := hv i
  omega

theorem IsTernary.mem_box {v : IntVec m} (hv : IsTernary v) : v ∈ intBox m 1 :=
  mem_intBox hv

theorem isTernary_of_mem_box {v : IntVec m} (hv : v ∈ intBox m 1) : IsTernary v := by
  induction m with
  | zero => intro i; exact Fin.elim0 i
  | succ m ih =>
    obtain ⟨a, ha, hv'⟩ := List.mem_flatMap.mp hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv'
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ha
    intro i
    refine Fin.cases ?_ (fun j => ih hu j) i
    simp only [Fin.cases_zero]
    rw [List.mem_range] at hk
    omega

theorem ternarySupport_le (v : IntVec m) : ternarySupport v ≤ m := by
  unfold ternarySupport
  exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_finRange)

end FJ.Lattices.LongShadows.IntLattice
