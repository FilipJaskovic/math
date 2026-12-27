import FJ.Lattices.LongShadows.SplitProperties
import FJ.Lattices.LongShadows.DescentCounting

/-!
# Transport of shortest classes and their signed orders

An integral isometry permutes the lifts and preserves their signs.
Pulling polynomial tests back along its rational extension gives
equality of orders in both directions.
-/

namespace FJ.Lattices.LongShadows.IntLattice

variable {n m d : Nat} {L : IntLattice n} {M : IntLattice m}
  {w x : IntVec n} {v : IntVec m}

/-- The ordinary signed moment of a test function on a shortest class. -/
noncomputable def signedEval (L : IntLattice n) (w : IntVec n) (F : RatVec n → Rat) : Rat :=
  sumListRat ((L.shortestLifts w).map fun x => L.ordinarySign w x * F (ofInt x))

private theorem eval_trivial (L : IntLattice n) (w : IntVec n) (F : RatVec n → Rat) :
    sumListRat ((L.shortestLifts w).map fun x =>
      L.twistedSign (SignChar.trivial n) w x * F (ofInt x)) = L.signedEval w F := by
  simp only [signedEval, twistedSign, SignChar.trivial, Rat.intCast_one, Rat.mul_one]

theorem signedEval_zero (hw : L.IsShortest w) (hd : d < L.sigma w)
    {F : RatVec n → Rat} (hF : PolyFun n d F) : L.signedEval w F = 0 := by
  rw [← eval_trivial]
  exact L.twistedOrder_vanishes hw _ hd hF

theorem signedEval_witness (hw : L.IsShortest w) :
    ∃ F, PolyFun n (L.sigma w) F ∧ L.signedEval w F ≠ 0 := by
  obtain ⟨F, hF, hn⟩ := L.exists_twistedOrder_witness hw (SignChar.trivial n)
  rw [eval_trivial] at hn
  exact ⟨F, hF, hn⟩

theorem sigma_le_of_signedEval (hw : L.IsShortest w)
    {F : RatVec n → Rat} (hF : PolyFun n d F) (hn : L.signedEval w F ≠ 0) :
    L.sigma w ≤ d := Nat.le_of_not_gt fun h => hn (signedEval_zero hw h hF)

theorem le_sigma_of_directional (hw : L.IsShortest w) (s : Nat)
    (h : ∀ d < s, ∀ z, L.signedEval w (fun x => L.dotQ x z ^ d) = 0) :
    s ≤ L.sigma w := by
  let μ : RatVec n → Rat := fun y => L.ordinarySign w (fun i => (y i).num)
  have hz : VanishesUpTo ((L.shortestLifts w).map ofInt) μ s := by
    apply (vanishesUpTo_iff_pow_dot L.bilin _ _ _).mpr
    intro d hd z
    rw [List.map_map]
    exact h d hd z
  apply Nat.le_of_not_gt
  intro hlt
  obtain ⟨F, hF, hn⟩ := signedEval_witness hw
  have he := hz _ hlt F hF
  rw [List.map_map] at he
  exact hn he

namespace PreservesDot

variable {f : IntVec n → IntVec m} (hf : PreservesDot L M f)

include hf

theorem sameMod2 (h : SameMod2 w x) : SameMod2 (f w) (f x) := by
  obtain ⟨p, rfl⟩ := h
  exact ⟨f p, by rw [hf.map_sub, hf.map_smul]⟩

theorem mem_lifts (hx : x ∈ L.shortestLifts w) : f x ∈ M.shortestLifts (f w) := by
  obtain ⟨h, hn⟩ := L.mem_shortestLifts.mp hx
  exact M.mem_shortestLifts.mpr ⟨hf.sameMod2 h, by rw [hf.norm, hf.norm, hn]⟩

theorem sign (w x : IntVec n) :
    M.ordinarySign (f w) (f x) = L.ordinarySign w x := by
  rw [ordinarySign, ordinarySign, ← hf.map_sub, hf.norm]

theorem shortest_of_image (hw : M.IsShortest (f w)) : L.IsShortest w := by
  intro x hx
  have h := hw _ (hf.sameMod2 hx)
  rw [hf.norm, hf.norm] at h
  exact h

theorem noUnitPart_of_image (hw : M.NoUnitPart (f w)) : L.NoUnitPart w := by
  intro p hp hn
  apply hw (f p) _ ((hf.norm p).trans hn)
  rw [IsPart, hf, hf.norm]
  exact hp

theorem eval_equiv (hs : Function.Surjective f) (w : IntVec n) (F : RatVec m → Rat) :
    L.signedEval w (fun x => F (extendRat f x)) = M.signedEval (f w) F := by
  let g y := Classical.choose (hs y)
  have hr : ∀ y, f (g y) = y := fun y => Classical.choose_spec (hs y)
  have hl : ∀ x, g (f x) = x := fun x => hf.injective (hr _)
  have hg := hf.inverse hr
  apply sumListRat_map_bij _ _ (L.shortestLifts_nodup _) (M.shortestLifts_nodup _) f g
    (fun _ hx => hf.mem_lifts hx)
    (fun y hy => by have h := hg.mem_lifts hy; rw [hl] at h; exact h)
    (fun _ _ => hl _) (fun _ _ => hr _)
  intro x _
  simp only [hf.sign, hf.extend_ofInt]

end PreservesDot

namespace LatticeEquivAt

private theorem shortest (e : LatticeEquivAt L w M v) (hv : M.IsShortest v) : L.IsShortest w := by
  obtain ⟨_, _, _, _, _, hd, rfl⟩ := e
  exact PreservesDot.shortest_of_image hd hv

theorem isShortest_iff (e : LatticeEquivAt L w M v) : L.IsShortest w ↔ M.IsShortest v :=
  ⟨shortest e.symm, shortest e⟩

private theorem noUnitPart (e : LatticeEquivAt L w M v) (hv : M.NoUnitPart v) :
    L.NoUnitPart w := by
  obtain ⟨_, _, _, _, _, hd, rfl⟩ := e
  exact PreservesDot.noUnitPart_of_image hd hv

theorem noUnitPart_iff (e : LatticeEquivAt L w M v) : L.NoUnitPart w ↔ M.NoUnitPart v :=
  ⟨noUnitPart e.symm, noUnitPart e⟩

private theorem char (e : LatticeEquivAt L w M v) (hw : L.IsCharCovector (ofInt w)) :
    M.IsCharCovector (ofInt v) := by
  obtain ⟨f, g, _, hr, _, hd, rfl⟩ := e
  have hf : PreservesDot L M f := hd
  rw [← hf.extend_ofInt]
  exact hf.extend_char (fun y => ⟨g y, hr y⟩) hw

theorem isCharCovector_iff (e : LatticeEquivAt L w M v) :
    L.IsCharCovector (ofInt w) ↔ M.IsCharCovector (ofInt v) := ⟨char e, char e.symm⟩

private theorem sigma_le (e : LatticeEquivAt L w M v) (hw : L.IsShortest w) :
    L.sigma w ≤ M.sigma v := by
  obtain ⟨F, hF, hn⟩ := signedEval_witness (e.isShortest_iff.mp hw)
  obtain ⟨f, g, _, hr, _, hd, rfl⟩ := e
  have hf : PreservesDot L M f := hd
  rw [← hf.eval_equiv (fun y => ⟨g y, hr y⟩)] at hn
  exact sigma_le_of_signedEval hw
    (PolyFun.comp_lin (fun j i => (f (unitInt i) j : Rat)) hF) hn

theorem sigma_eq (e : LatticeEquivAt L w M v) : L.sigma w = M.sigma v := by
  by_cases hw : L.IsShortest w
  · exact Nat.le_antisymm (sigma_le e hw) (sigma_le e.symm (e.isShortest_iff.mp hw))
  · have hv : ¬ M.IsShortest v := fun h => hw (e.isShortest_iff.mpr h)
    simp only [sigma, twistedOrder, dif_neg hw, dif_neg hv]

end LatticeEquivAt

theorem IsShortest.normI_eq (hw : L.IsShortest w) (hx : L.IsShortest x)
    (h : SameMod2 w x) : L.normI w = L.normI x := Int.le_antisymm (hw _ h) (hx _ h.symm)

theorem sigma_eq_of_sameMod2 (hw : L.IsShortest w) (hx : L.IsShortest x)
    (h : SameMod2 w x) : L.sigma w = L.sigma x :=
  L.sigma_eq_of_mem_shortestLifts hx (L.mem_shortestLifts.mpr ⟨h.symm, hw.normI_eq hx h⟩)

end FJ.Lattices.LongShadows.IntLattice
