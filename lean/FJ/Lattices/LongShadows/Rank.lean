import FJ.Lattices.LongShadows.RankAPI
import FJ.Lattices.LongShadows.Transfer
import FJ.Lattices.LongShadows.Frames
import FJ.Lattices.LongShadows.Blocks
import FJ.Lattices.LongShadows.Projection
import FJ.Lattices.LongShadows.Split

/-!
# Sharp class and rank bounds

The forward splitting and the order inequality are finite theorems.
The converse uses Proposition 6.1 only on the model. For the rank
bound that proposition is needed on arbitrary unimodular lattices.
We keep it as the explicit argument `θ` throughout.
-/

namespace FJ.Lattices.LongShadows.IntLattice

variable {n : Nat} {L : IntLattice n}

/-- Equality in the finite order bound forces the model splitting. -/
theorem split_of_sharp (L : IntLattice n)
    {W : IntVec n} (hW : L.IsShortest W) (hno : L.NoUnitPart W)
    (heq : 15 * L.sigma W = 11 * L.normNat W) :
    ∃ k : Nat, L.HasO23Class W k := by
  obtain ⟨k, W', f, hm, hn, hf, ho⟩ := L.frames_of_sharp theoremC
    (L.hammingRecovery theoremC_add eligiblePivot terminalBalance) hW hno heq
  exact ⟨k, (hasO23Class_of_frames hn f hf ho).of_sameMod2 (L.mem_shortestLifts.mp hm).1.symm⟩


theorem O23_W_order (θ : ThetaBound) : O23.sigma O23_W = 11 := by
  have ha := (θ O23 O23_unimodular O23_W O23_W_char O23_W_shortest).2
  have hb := O23.theoremB_ineq O23_W_shortest (fun v _ => O23_no_units v)
  rw [O23_W_normNat] at ha hb
  omega

/-- The order inequality and its equality statement. -/
theorem theoremB (θ : ThetaBound) (L : IntLattice n) {w : IntVec n}
    (hw : L.IsShortest w) (hno : L.NoUnitPart w) :
    15 * L.sigma w ≤ 11 * L.normNat w ∧
      (15 * L.sigma w = 11 * L.normNat w ↔ ∃ k, L.HasO23Class w k) :=
  ⟨L.theoremB_ineq hw hno, L.split_of_sharp hw hno,
    fun ⟨_, h⟩ => h.equality hw (O23_W_order θ)⟩

private theorem min_rep (hu : L.IsUnimodular) :
    ∃ w, L.IsCharCovector (ofInt w) ∧ L.IsShortest w ∧ (L.normNat w : Rat) = L.charMin := by
  obtain ⟨q, hq, hn⟩ := L.exists_charMin_witness
  obtain ⟨w, rfl⟩ := hu q hq.1
  refine ⟨w, hq, ?_, ?_⟩
  · intro v hv
    obtain ⟨p, rfl⟩ := hv
    have hc : L.IsCharCovector (ofInt (subInt w (smulInt 2 p))) := by
      refine ⟨fun x => ⟨_, L.dotQ_ofInt _ x⟩, fun x => ?_⟩
      obtain ⟨k, hk⟩ := hq.2 x
      rw [L.dotQ_ofInt] at hk
      refine ⟨k - L.dotI p x, ?_⟩
      rw [L.dotQ_ofInt, L.dotI_sub_left, L.dotI_smul_left, Rat.intCast_sub,
        Rat.intCast_mul, Rat.intCast_sub]
      grind
    have h := L.charMin_le hc
    rw [← hn, L.normQ_ofInt, L.normQ_ofInt] at h
    exact Rat.intCast_le_intCast.mp h
  · rw [← hn, L.normQ_ofInt, ← L.normNat_cast, Rat.intCast_natCast]

private theorem unimodular_case (θ : ThetaBound) (hu : L.IsUnimodular)
    (hno : ∀ v, ¬L.IsUnit v) :
    23 * L.charMin ≤ 15 * (n : Rat) ∧
      (23 * L.charMin = 15 * (n : Rat) → ∃ k, LatticeEquiv L (orthPow O23 k)) := by
  obtain ⟨w, hc, hw, hn⟩ := min_rep hu
  have hno' : L.NoUnitPart w := fun p _ => hno p
  have ha := (θ L hu w hc hw).2
  have hb := L.theoremB_ineq hw hno'
  have hnat : 23 * L.normNat w ≤ 15 * n := by omega
  have hq := Rat.natCast_le_natCast.mpr hnat
  rw [Rat.natCast_mul, Rat.natCast_mul, hn] at hq
  refine ⟨hq, fun he => ?_⟩
  have he' : 23 * L.normNat w = 15 * n := by
    apply Rat.natCast_inj.mp
    rw [Rat.natCast_mul, Rat.natCast_mul, hn]
    exact he
  obtain ⟨k, hk⟩ := L.split_of_sharp hw hno' (by omega)
  have := hk.norm hw
  exact ⟨k, hk.equiv_of_rank (by omega)⟩

private theorem reduced_case (θ : ThetaBound) (hno : ∀ v, ¬L.IsUnit v) :
    23 * L.charMin ≤ 15 * (n : Rat) ∧
      (23 * L.charMin = 15 * (n : Rat) → ∃ k, LatticeEquiv L (orthPow O23 k)) := by
  obtain ⟨N, hN, U, hu, hn, hc, hg⟩ := L.exists_transfer hno 3
  obtain ⟨ha, he⟩ := unimodular_case θ hu hn
  rw [Rat.natCast_mul] at ha he
  have hp := Rat.natCast_pos.mpr hN
  have hscale := Rat.mul_le_mul_of_nonneg_left hc (by decide : (0 : Rat) ≤ 23)
  have hb : (N : Rat) * (23 * L.charMin) ≤ N * (15 * (n : Rat)) := by grind
  refine ⟨Rat.le_of_mul_le_mul_left hb hp, fun h => ?_⟩
  have heq : 23 * U.charMin = 15 * ((N : Rat) * n) := by
    have := congrArg (fun z : Rat => (N : Rat) * z) h
    grind
  obtain ⟨k, hk⟩ := he heq
  have hL := hg ((hk.generatedUpTo_iff 3).mpr (O23_generated.orthPow k))
  exact (unimodular_case θ hL hno).2 h

/-- Theorem A for all integral lattices, with Proposition 6.1 as input. -/
theorem rank_bound (θ : ThetaBound) : RankBound := by
  intro n L
  rw [L.charMin_reduction]
  have := L.reducedLattice.charMin_nonneg
  have := (reduced_case θ L.reducedLattice_no_units).1
  constructor <;> grind

/-- Equality in the upper rank bound is precisely a power of the model
after removal of the unit lines. -/
theorem rank_eq (θ : ThetaBound) : RankEquality O23 := by
  intro n L
  rw [L.charMin_reduction]
  constructor
  · intro he
    exact (reduced_case θ L.reducedLattice_no_units).2 (by grind)
  · rintro ⟨k, hk⟩
    rw [hk.charMin_eq, O23_pow_charMin, hk.rank_eq, Rat.natCast_mul]
    grind

end FJ.Lattices.LongShadows.IntLattice
