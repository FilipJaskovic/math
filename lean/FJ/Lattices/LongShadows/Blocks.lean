import FJ.Lattices.LongShadows.Axis
import FJ.Lattices.LongShadows.BlocksBasis
import FJ.Lattices.LongShadows.BlocksSystem
import FJ.Lattices.LongShadows.Circuits
import FJ.Lattices.LongShadows.Cycles
import FJ.Lattices.LongShadows.Packing
import FJ.Lattices.LongShadows.Phase

/-!
# Hamming recovery

The phase bound and path argument identify the triangles of every
leading list. Quadratic moments provide the replacements needed to
identify the full seven-point blocks.
-/

namespace FJ.Lattices.LongShadows.IntLattice

variable {m n k : Nat} {L : IntLattice n} {a b w : IntVec n}

/-- The binary relations of a leading list are exactly unions of
disjoint triangles. -/
theorem LeadingList.triangles_of (T : L.LeadingList a b w m)
    (hC : TwoPartBound) (hE : EligiblePivot) (hT : TerminalBalance)
    (hno : L.NoUnitPart w) (hA : L.loss a = L.loss w) (hB : L.loss b = L.loss w)
    (hr : L.loss w = 2*k) (hm : m = 3*k) : Nonempty (Circuits.Triangles T.H k) := by
  have ho := T.orthonormal_of hC hE hno hA hB hr hm
  have hp := T.labelPaths_of hC hE hT hno hA hB hr hm
  have hsel := T.selector hC hB hr hm ho
  obtain ⟨B⟩ := Circuits.binaryBlocks hp.subgroup hp.no_zero hp.distinct hsel
  obtain ⟨hd, hsg, hl⟩ := hp.triangles hm (T.labelSupportBound hr) B
  exact ⟨B.toTriangles hsg hd hl⟩

/-- Recover both layers and the integral masks for any equality partition. -/
theorem hammingRecovery (L : IntLattice n)
    (hC : TwoPartBound) (hE : EligiblePivot) (hT : TerminalBalance) :
    L.HammingRecovery := by
  intro a b w ha hb hab hs hno hA hB k hr hn hnb
  have hm : L.sigma w = 3*k := by have := (L.sigma_parity ha.right_shortest).2; omega
  refine Blocks.recover (L := L) (a := a) (b := b) (w := w) ⟨ha, hb, hab, hs⟩ hm hn ?_
  intro T
  have ho := T.orthonormal_of hC hE hno hA hB hr hm
  obtain ⟨U⟩ := T.triangles_of hC hE hT hno hA hB hr hm
  exact ⟨⟨U⟩, T.replacement_moment hC hB hr hm ho hnb U⟩

/-- In the recovered orthonormal basis the lift span has arbitrary rational
coordinates. The shortest lifts have sign coordinates, with negative masks
running through precisely the direct product of the Hamming codes. -/
theorem hamming (hC : TwoPartBound) (hE : EligiblePivot) (hT : TerminalBalance)
    (ha : L.ExternalFor a w) (hb : L.ExternalFor b w)
    (hab : L.dotI a b = 0) (hs : L.IsShortest (addInt (addInt a b) w))
    (hno : L.NoUnitPart w) (hA : L.loss a = L.loss w) (hB : L.loss b = L.loss w)
    (hr : L.loss w = 2*k) (hn : L.normNat w = 7*k) (hnb : L.normNat b = 4*k) :
    ∃ H : L.HammingFrame a b w k,
      (∀ c y, H.vector c = y ↔ L.U w y ∧ ∀ i g, L.dotQ (H.v i g) y = c i g) ∧
      H.vector (fun _ _ => 1) = ofInt w ∧
      (∀ x ∈ L.shortestLifts w, ∃ s, H.Signs x s ∧ ∀ i, Frames.Hamming (s i)) ∧
      (∀ s, (∃ x ∈ L.shortestLifts w, H.Signs x s) ↔ ∀ i, Frames.Hamming (s i)) := by
  obtain ⟨H⟩ := L.hammingRecovery hC hE hT a b w ha hb hab hs hno hA hB hr hn hnb
  exact ⟨H, H.basis, H.all_ones, fun _ => H.negative_masks, H.negative_masks_iff⟩

end FJ.Lattices.LongShadows.IntLattice
