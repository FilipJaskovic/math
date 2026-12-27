import FJ.Lattices.LongShadows.FacesDefs

/-!
# Boolean coordinates in the relation sum

A binary vector encodes a subset of the chosen indices. Its sign is the parity
of the intersection with the prescribed set `J`.
-/

namespace FJ.Lattices.LongShadows.IntLattice

open Classical

variable {m : Nat}

def bitVec (x : Fin m → Bool) : IntVec m := fun i => if x i then 1 else 0

def bitSign (J x : Fin m → Bool) : Int :=
  (-1 : Int) ^ ((List.finRange m).filter fun i => J i && x i).length

theorem LeadingList.exists_ternary_list {n : Nat} {L : IntLattice n} {a b w : IntVec n}
    (T : L.LeadingList a b w m) :
    ∃ R : List (IntVec m), R.Nodup ∧ ∀ h, h ∈ R ↔ T.H h ∧ IsTernary h := by
  refine ⟨(intBox m 1).filter (fun h => decide (T.H h)), (intBox_nodup _ _).filter _, ?_⟩
  intro h
  rw [List.mem_filter, decide_eq_true_eq]
  exact ⟨fun ⟨hm, hh⟩ => ⟨hh, isTernary_of_mem_box hm⟩,
    fun ⟨hh, ht⟩ => ⟨ht.mem_box, hh⟩⟩

end FJ.Lattices.LongShadows.IntLattice
