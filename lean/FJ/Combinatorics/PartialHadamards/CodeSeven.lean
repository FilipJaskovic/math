import FJ.Combinatorics.PartialHadamards.CodeOptimaBasic
import FJ.Combinatorics.PartialHadamards.RecognizeSeven
import FJ.Lattices.LongShadows.Rank

/-!
Seven-row completion at odd modulus via the sharp rank bound.
-/

namespace FJ.Combinatorics.PartialHadamards.IsPartialHadamard

open FJ.Lattices.LongShadows

variable (θ : IntLattice.ThetaBound)
include θ

variable {m n : Nat} {L : List (IntVec n)} {E : ModCode m n}

/-- Every self-dual extension of the normalized rows supplies the missing
lines inside that same code. -/
theorem complete_in_every_extension (hL : IsPartialHadamard L)
    (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2 = 1) (hgap : n - L.length ≤ 7)
    (hone : ones n ∈ L) (hE : E.IsCode) (hle : rowSpan m L ≤ E) :
    ∃ R, R ⊆ rows E ∧ IsPartialHadamard (L ++ R) ∧ (L ++ R).length = n := by
  have hr := Nat.le_trans (hL.r_le_missing (by omega) hone hle) hgap
  have hz := ModCode.IsCode.r_eq_zero_of_le_seven (IntLattice.rank_bound θ) hE hn hm hodd hr
  have ht := hE.t_add_r hn hm hodd
  obtain ⟨R, hs, hp, hlen⟩ := hL.extend_to_t hn hm hodd hone hE hle
  exact ⟨R, hs, hp, by omega⟩

/-- At odd `m ≥ 3`, any partial Hadamard matrix of width `4m` missing at most
seven rows can be completed with its original column signs and row order. -/
theorem completable_of_seven (hL : IsPartialHadamard L)
    (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2 = 1) (hgap : n - L.length ≤ 7) :
    Completable L := by
  obtain ⟨a, ha⟩ : ∃ a, a ∈ L := by
    cases L with
    | nil => simp at hgap; omega
    | cons a _ => exact ⟨a, by simp⟩
  have hs := hL.sign _ ha
  have hp := hL.map_flipColumns hs
  have ho := hL.ones_mem_map ha
  obtain ⟨E, hE, hle⟩ := hp.exists_extension hn hodd ho
  obtain ⟨R, _, hR, hlen⟩ := hp.complete_in_every_extension θ hn hm hodd
    (by simpa using hgap) ho hE hle
  exact (completable_map_iff hs).mp ⟨R, hR, hlen⟩

end FJ.Combinatorics.PartialHadamards.IsPartialHadamard
