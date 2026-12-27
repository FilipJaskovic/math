import FJ.Combinatorics.PartialHadamards.PairedTransform
import FJ.Combinatorics.PartialHadamards.PathsDual

/-!
# Self-duality and index of paired codes

Both assertions hold for arbitrary half length and any pair of nested submodules.
No basis of a submodule or of its reduction is used.
-/

namespace FJ.Combinatorics.PartialHadamards.Paired

open FJ.Lattices.LongShadows

variable {m r ν : Nat} {U V : ModCode m ν}

def second (ν : Nat) : IntVec (ν + ν) := join (ones ν) (negInt (ones ν))

theorem ones_mem (r : Nat) (hu : ones ν ∈ U) (hv : ones ν ∈ U.perp) :
    ones (ν + ν) ∈ E r U :=
  ⟨U.sub_mem hu (U.smul_mem r hu), U.perp.add_mem hv (U.perp.smul_mem r hv)⟩

theorem second_mem (r : Nat) (hu : ones ν ∈ U) (hv : ones ν ∈ U.perp) :
    second ν ∈ E r U := by
  rw [mem_E, readU, readV, second, left_join, right_join]
  exact ⟨U.sub_mem hu (U.smul_mem r (U.neg_mem hu)),
    U.perp.add_mem hv (U.perp.smul_mem r (U.perp.neg_mem hv))⟩

/-- Under inclusion, the intersection has the smaller first half and the smaller
orthogonal complement in the second half. -/
theorem mem_inter_iff (huv : U ≤ V) {p : IntVec (ν + ν)} :
    p ∈ (E r U).inter (E r V) ↔ readU r p ∈ U ∧ readV r p ∈ V.perp :=
  ⟨fun hp => ⟨hp.1.1, hp.2.2⟩, fun hp =>
    ⟨⟨hp.1, ModCode.perp_antitone huv hp.2⟩, ⟨huv hp.1, hp.2⟩⟩⟩

namespace Root

variable (h : Root m r)
include h

theorem isotropic (U : ModCode m ν) : (E r U).IsIsotropic := by
  intro p hp q hq
  apply h.cancel_two
  have ha : (m : Int) ∣ dotI (readU r p) (readV r q) := by
    rw [dotI_comm]
    exact hq.2 hp.1
  have hb : (m : Int) ∣ dotI (readV r p) (readU r q) := hp.2 hq.1
  have hs := Int.dvd_sub (Int.dvd_add ha hb) (h.pairing p q)
  rwa [show dotI (readU r p) (readV r q) + dotI (readV r p) (readU r q) -
    (dotI (readU r p) (readV r q) + dotI (readV r p) (readU r q) - 2 * dotI p q) =
      2 * dotI p q by omega] at hs

private theorem join_pos_mem {s : IntVec ν} (hs : s ∈ U) :
    join s (smulInt r s) ∈ E r U := by
  rw [mem_E, readU, readV, left_join, right_join]
  refine ⟨U.sub_mem hs (U.smul_mem _ (U.smul_mem _ hs)), U.perp.mem_of_dvd ?_⟩
  intro i
  simp only [addInt, smulInt]
  rw [show s i + r * (r * s i) = ((r : Int) * r + 1) * s i by grind]
  exact Int.dvd_mul_of_dvd_left h.sq

private theorem join_neg_mem {t : IntVec ν} (ht : t ∈ U.perp) :
    join t (smulInt (-(r : Int)) t) ∈ E r U := by
  rw [mem_E, readU, readV, left_join, right_join]
  refine ⟨U.mem_of_dvd ?_, U.perp.add_mem ht (U.perp.smul_mem _ (U.perp.smul_mem _ ht))⟩
  intro i
  simp only [subInt, smulInt]
  rw [show t i - r * (-(r : Int) * t i) = ((r : Int) * r + 1) * t i by grind]
  exact Int.dvd_mul_of_dvd_left h.sq

/-- Testing against the two separate halves gives the reverse inclusion
by double perpendicularity. -/
theorem selfDual (U : ModCode m ν) : (E r U).IsSelfDual := by
  apply ModCode.le_antisymm _ (h.isotropic U)
  intro p hp
  constructor
  · rw [← U.perp_perp h.pos]
    intro t ht
    have hh := hp (h.join_neg_mem ht)
    rw [dot_split, left_join, right_join, dotI_smul_right, Int.neg_mul] at hh
    rw [readU, dotI_sub_left, dotI_smul_left, Int.sub_eq_add_neg]
    exact hh
  · intro s hs
    have hh := hp (h.join_pos_mem hs)
    rw [dot_split, left_join, right_join, dotI_smul_right] at hh
    rw [readV, dotI_add_left, dotI_smul_left]
    exact hh

theorem card_eq (U : ModCode m ν) : (E r U).card = m ^ ν := by
  have he := (h.selfDual U).card_eq h.pos (show 2 ∣ ν + ν by omega)
  rwa [show (ν + ν) / 2 = ν by omega] at he

theorem isCode (hu : ones ν ∈ U) (hv : ones ν ∈ U.perp) : (E r U).IsCode :=
  ⟨h.selfDual U, ones_mem r hu hv⟩

/-- Projecting onto the growing half identifies the two quotients. -/
theorem index_eq (huv : U ≤ V) : (E r U).index (E r V) = V.index U := by
  rw [ModCode.index_symm h.pos (h.selfDual U) (h.selfDual V)]
  symm
  apply (V.indexEq_iff U h.pos).mp
  refine ((E r V).indexEq (E r U) h.pos).transport U.subgroup (readU r)
    (fun hp => hp.1) ?_ ?_
  · intro p q hp hq
    change subInt (readU r p) (readU r q) ∈ U ↔ subInt p q ∈ E r U
    rw [mem_E, readU_sub, readV_sub]
    exact ⟨fun hh => ⟨hh, ModCode.perp_antitone huv (V.perp.sub_mem hp.2 hq.2)⟩, fun hh => hh.1⟩
  · intro s hs
    refine ⟨restore m r s (zeroInt ν), h.restore_mem.mpr ⟨hs, V.perp.zero_mem⟩,
      U.mem_of_dvd ?_⟩
    intro i
    rw [subInt, ← Int.dvd_neg, Int.neg_sub]
    exact h.readU_restore s (zeroInt ν) i

end Root
end FJ.Combinatorics.PartialHadamards.Paired
