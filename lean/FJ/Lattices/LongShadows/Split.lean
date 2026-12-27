import FJ.Lattices.LongShadows.SplitFrame
import FJ.Lattices.LongShadows.SplitOrder
import FJ.Lattices.LongShadows.Descent

/-!
# The model class on an orthogonal summand

The class of the repeated shortest characteristic vector on the
rank-23 factors, extended by zero on the complement, has norm `15k`.
Its signed order is `k` times the order on one factor. Both assertions
apply to every shortest lift of this class.
-/

namespace FJ.Lattices.LongShadows.IntLattice

variable {n k : Nat} {L : IntLattice n} {w v : IntVec n}

theorem hasO23Class_zero (L : IntLattice n) : L.HasO23Class (zeroInt n) 0 :=
  hasO23Class_of_frames L.normNat_zeroInt (fun i => Fin.elim0 i)
    (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)

namespace HasO23Class

theorem of_sameMod2 (h : L.HasO23Class w k) (hv : SameMod2 w v) : L.HasO23Class v k := by
  obtain ⟨m, M, _, hr, ⟨f, g, hl, hh, ha, hd, rfl⟩, hs⟩ := h
  have hf : PreservesDot L ((O23.orthPow k).orthSum M) f := hd
  exact ⟨m, M, f v, hr, ⟨f, g, hl, hh, ha, hd, rfl⟩, (hf.sameMod2 hv).symm.trans hs⟩

theorem norm (h : L.HasO23Class w k) (hw : L.IsShortest w) : L.normNat w = 15 * k := by
  obtain ⟨m, M, z, _, he, hs⟩ := h
  have hv := (O23_W_shortest.powVec k).join M.isShortest_zeroInt
  have hz := he.isShortest_iff.mp hw
  have hn : ((O23.orthPow k).orthSum M).normNat z =
      ((O23.orthPow k).orthSum M).normNat (joinVec (powVec O23_W k) (zeroInt m)) :=
    congrArg Int.toNat (hz.normI_eq hv hs)
  rw [he.normNat_eq]
  exact hn.trans (by rw [normNat_join, O23_pow_norm, normNat_zeroInt, Nat.add_zero])

theorem sigma (h : L.HasO23Class w k) (hw : L.IsShortest w) :
    L.sigma w = O23.sigma O23_W * k := by
  obtain ⟨m, M, z, _, he, hs⟩ := h
  have hv := (O23_W_shortest.powVec k).join M.isShortest_zeroInt
  have hz := he.isShortest_iff.mp hw
  rw [he.sigma_eq, sigma_eq_of_sameMod2 hz hv hs, sigma_join (O23_W_shortest.powVec k)
    M.isShortest_zeroInt, sigma_powVec O23_W_shortest, sigma_zeroInt, Nat.add_zero]

theorem norm_sigma (h : L.HasO23Class w k) (hw : L.IsShortest w)
    (hσ : O23.sigma O23_W = 11) : L.normNat w = 15 * k ∧ L.sigma w = 11 * k :=
  ⟨h.norm hw, by rw [h.sigma hw, hσ]⟩

theorem noUnitPart (h : L.HasO23Class w k) (hw : L.IsShortest w) : L.NoUnitPart w := by
  obtain ⟨m, M, z, _, he, hs⟩ := h
  have hno : (O23.orthPow k).NoUnitPart (powVec O23_W k) :=
    fun p _ => no_units_orthPow O23_no_units k p
  have hjoin := NoUnitPart.join (O23_W_shortest.powVec k) M.isShortest_zeroInt
    hno M.noUnitPart_zeroInt
  have hv := (O23_W_shortest.powVec k).join M.isShortest_zeroInt
  have hz := he.isShortest_iff.mp hw
  apply he.noUnitPart_iff.mpr
  exact NoUnitPart.of_mem_shortestLifts _ hv hjoin
    ((mem_shortestLifts _).mpr ⟨hs.symm, hz.normI_eq hv hs⟩)

theorem equality (h : L.HasO23Class w k) (hw : L.IsShortest w)
    (hσ : O23.sigma O23_W = 11) : 15 * L.sigma w = 11 * L.normNat w := by
  obtain ⟨hn, he⟩ := h.norm_sigma hw hσ
  omega

end HasO23Class

end FJ.Lattices.LongShadows.IntLattice
