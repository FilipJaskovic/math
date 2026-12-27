import FJ.Lattices.LongShadows.PackingCompose
import FJ.Lattices.LongShadows.Project

/-!
# Existence of every simultaneous projection
-/

namespace FJ.Lattices.LongShadows.IntLattice.LeadingList.Bulk

open Classical FJ.BinaryShadows Circuits

variable {m n : Nat} {L : IntLattice n} {a b w : IntVec n}
  {T : L.LeadingList a b w m} {P : List (Fin m)}

theorem singleton (ho : Ortho T) {i : Fin m} (h2 : Two T.H i) :
    Nonempty (Bulk T [i]) := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ m =>
    by_cases h : ∃ t, ofInt t = T.f i
    · obtain ⟨t, ht⟩ := h
      exact single_unit ho h2 ht
    · obtain ⟨E⟩ := T.project_of_nonintegral i (SignChar.trivial n) h2 rfl h
      exact single_project ho h2 E

/-- Only the positions being removed need have binary labels. -/
theorem project (ho : Ortho T) (hp : P.Nodup) (h2 : ∀ i ∈ P, Two T.H i) :
    Nonempty (Bulk T P) := by
  induction P with
  | nil => exact empty ho
  | cons i P ih =>
    obtain ⟨hi, hn⟩ := List.nodup_cons.mp hp
    obtain ⟨D⟩ := ih hn (fun j hj => h2 j (List.mem_cons_of_mem _ hj))
    obtain ⟨j, hj⟩ := D.survive i hi
    have hu := h2 i (by simp)
    obtain ⟨E⟩ := singleton D.s_ortho (D.next_two hi hu hj)
    exact D.cons E hi hu hj

end FJ.Lattices.LongShadows.IntLattice.LeadingList.Bulk
