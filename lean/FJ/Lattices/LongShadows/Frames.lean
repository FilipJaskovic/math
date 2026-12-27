import FJ.Lattices.LongShadows.FramesBlock
import FJ.Lattices.LongShadows.Descent

/-!
# Section 11. From an equality partition to orthogonal rank-23 frames

The first change of partition identifies both eights attached to each
seven. A second change supplies the three independent plane masks in
the same block. The recognition and splitting theorems use these frames
without any restriction on the determinant or the ambient dimension.
-/

namespace FJ.Lattices.LongShadows.IntLattice

variable {n k : Nat} {L : IntLattice n}

/-- Recover all blocks of the specified equality partition.
The lift need only belong to the shortest class of the original W. -/
theorem HammingRecovery.frames (R : L.HammingRecovery) {W a b w : IntVec n}
    (hW : L.IsShortest W) (hno : L.NoUnitPart W)
    (hmem : addInt (addInt a b) w ∈ L.shortestLifts W)
    (hab : L.dotI a b = 0) (haw : L.dotI a w = 0) (hbw : L.dotI b w = 0)
    (hna : L.normNat a = 4*k) (hnb : L.normNat b = 4*k) (hnw : L.normNat w = 7*k)
    (hLW : L.loss W = 2*k) (hLa : L.loss a = 2*k) (hLb : L.loss b = 2*k)
    (hLw : L.loss w = 2*k) :
    ∃ f : Fin k → Fin 23 → RatVec n,
      (∀ i, Model.Frame L (addInt (addInt a b) w) (f i)) ∧
      (∀ i j, i ≠ j → ∀ u v, L.dotQ (f i u) (f j v) = 0) := by
  obtain ⟨hs, hn⟩ := L.mem_shortestLifts.mp hmem
  let D : Frames.Partition L (addInt (addInt a b) w) k :=
    ⟨a, b, w, rfl, IsShortest.of_sameMod2_eq_norm L hW hs hn,
      NoUnitPart.of_mem_shortestLifts L hW hno hmem, hab, haw, hbw, hna, hnb, hnw,
      (L.loss_eq_of_mem_shortestLifts hW hmem).trans hLW, hLa, hLb, hLw⟩
  let F := D.chart R
  exact ⟨F.block, F.frame, F.block_orth⟩

/-- At equality a shortest lift of the prescribed class is supported on
orthogonal model frames. The case k = 0 gives the empty family. -/
theorem frames_of_sharp (L : IntLattice n) (hC : TheoremCStatement) (R : L.HammingRecovery)
    {W : IntVec n} (hW : L.IsShortest W) (hno : L.NoUnitPart W)
    (heq : 15 * L.sigma W = 11 * L.normNat W) :
    ∃ (k : Nat) (W' : IntVec n) (f : Fin k → Fin 23 → RatVec n),
      W' ∈ L.shortestLifts W ∧ L.normNat W' = 15*k ∧ (∀ i, Model.Frame L W' (f i)) ∧
      (∀ i j, i ≠ j → ∀ u v, L.dotQ (f i u) (f j v) = 0) := by
  obtain ⟨k, a, b, w, hmem, hab, haw, hbw, _, _, _, _, hna, hnb, hnw, hLW, hLa, hLb, hLw⟩ :=
    L.equality_setup_of_sharp hC hW hno heq
  obtain ⟨f, hf, ho⟩ := R.frames hW hno hmem hab haw hbw hna hnb hnw hLW hLa hLb hLw
  refine ⟨k, _, f, hmem, ?_, hf, ho⟩
  have := (L.sigma_parity hW).2
  have := (L.mem_shortestLifts.mp hmem).2
  have := L.normNat_cast W
  have := L.normNat_cast (addInt (addInt a b) w)
  omega

end FJ.Lattices.LongShadows.IntLattice
