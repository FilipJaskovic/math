import FJ.Combinatorics.PartialHadamards.SignsMinimum
import FJ.Lattices.LongShadows.SplitEmbedding

/-!
# The sum-zero lattice and the all-ones line

The inclusion of the sum-zero subgroup is an isometry onto the integral
orthogonal complement of the all-ones unit. We identify the two reduced
lattices, construct a model of rank `n-1` for `K(E)`, and transport
unimodularity and the characteristic minimum.
-/

namespace FJ.Combinatorics.PartialHadamards

open FJ.Lattices.LongShadows Classical
open IntLattice (PreservesDot LatticeEquiv orthSum stdLattice sumMap joinVec sumMap_join)

variable {m n r s : Nat} {E : ModCode m n} {U : IntLattice r} {V : IntLattice s}
  {P Q : IntVec n → Prop}

namespace ScaledModel

theorem inclusion (M : ScaledModel P U) (N : ScaledModel Q V) (hn : 0 < n)
    (h : ∀ {x}, P x → Q x) :
    ∃ f, PreservesDot U V f ∧ ∀ u, N.vec (f u) = M.vec u := by
  let f (u : IntVec r) := choose (N.onto (h (M.mem u)))
  have hf (u : IntVec r) : N.vec (f u) = M.vec u := choose_spec (N.onto (h (M.mem u)))
  refine ⟨f, fun u v => ?_, hf⟩
  apply Int.eq_of_mul_eq_mul_left (show (n : Int) ≠ 0 by omega)
  rw [← N.dot, hf, hf, M.dot]

theorem equiv (M : ScaledModel P U) (N : ScaledModel P V) (hn : 0 < n) :
    LatticeEquiv U V := by
  obtain ⟨f, hf, he⟩ := M.inclusion N hn (fun h => h)
  have hs : Function.Surjective f := by
    intro v
    obtain ⟨u, hu⟩ := M.onto (N.mem v)
    exact ⟨u, N.inj ((he u).trans hu)⟩
  exact (hf.equivAt hs (zeroInt r)).equiv

/-- Removing a single unit line commutes with removing all unit lines. -/
private theorem reduced_of_complement {e : IntVec r} {g : IntVec s → IntVec r}
    (he : U.IsUnit e) (hg : PreservesDot V U g)
    (hr : ∀ x, U.dotI e x = 0 ↔ ∃ v, g v = x) :
    LatticeEquiv U.reducedLattice V.reducedLattice := by
  apply U.reducedInclusion_dot.equiv_of_range (hg.comp V.reducedInclusion_dot)
  intro x
  rw [← U.reducedInclusion_range]
  constructor
  · intro hx
    obtain ⟨v, rfl⟩ := (hr x).mp (hx _ he)
    have hv : V.redSubgroup v := by
      intro w hw
      rw [← hg]
      exact hx _ ((hg.norm w).trans hw)
    obtain ⟨u, hu⟩ := (V.reducedInclusion_range v).mp hv
    exact ⟨u, congrArg g hu⟩
  · rintro ⟨u, rfl⟩
    let v := V.reducedInclusion u
    have hv := (V.reducedInclusion_range v).mpr ⟨u, rfl⟩
    have hp := (hr (g v)).mpr ⟨v, rfl⟩
    intro y hy
    change U.dotI y (g v) = 0
    by_cases h : y = e
    · rw [h, hp]
    by_cases h' : y = negInt e
    · rw [h', U.dotI_neg_left, hp, Int.neg_zero]
    have horth : U.dotI e y = 0 := by
      rw [U.dotI_comm]
      exact U.unit_orth hy he h h'
    obtain ⟨z, rfl⟩ := (hr y).mp horth
    rw [hg]
    exact hv z ((hg.norm z).symm.trans hy)

/-- A sum-zero model and a full model of a code differ by the all-ones unit. -/
theorem split_K (M : ScaledModel E.L U) (N : ScaledModel E.K V)
    (hE : E.IsCode) (hn : 0 < n) :
    LatticeEquiv U (orthSum (stdLattice 1) V) ∧
      LatticeEquiv U.reducedLattice V.reducedLattice := by
  obtain ⟨e, he⟩ := M.onto hE.ones_mem_L
  have he1 : U.IsUnit e := by
    rw [M.isUnit_iff hn, he, dotI_ones_left, sum_ones]
  obtain ⟨g, hg, heg⟩ := N.inclusion M hn (fun h => (ModCode.K_iff.mp h).1)
  have hr (x : IntVec r) : U.dotI e x = 0 ↔ ∃ v, g v = x := by
    have hsum : sumFinInt (M.vec x) = (n : Int) * U.dotI e x := by
      rw [← dotI_ones_left, ← he, M.dot]
    constructor
    · intro h
      rw [h, Int.mul_zero] at hsum
      obtain ⟨v, hv⟩ := N.onto (ModCode.K_iff.mpr ⟨M.mem x, hsum⟩)
      exact ⟨v, M.inj ((heg v).trans hv)⟩
    · rintro ⟨v, rfl⟩
      rw [heg, (N.mem v).2.1] at hsum
      exact (Int.mul_eq_zero.mp hsum.symm).resolve_left (by omega)
  refine ⟨?_, reduced_of_complement he1 hg hr⟩
  let f : IntVec 1 → IntVec r := fun t => smulInt (t 0) e
  have hf : PreservesDot (stdLattice 1) U f := by
    intro t u
    unfold f
    rw [U.dotI_smul_left, U.dotI_smul_right, show U.dotI e e = 1 from he1,
      Int.mul_one, IntLattice.dotI_stdLattice, sumFinInt_succ]
    exact (Int.add_zero _).symm
  have hp (t : IntVec 1) (v : IntVec s) : U.dotI (f t) (g v) = 0 := by
    unfold f
    rw [U.dotI_smul_left, (hr _).mpr ⟨v, rfl⟩, Int.mul_zero]
  have hs : Function.Surjective (sumMap f g) := by
    intro x
    obtain ⟨c, y, hy, hx⟩ := hE.split_L (M.mem x)
    obtain ⟨v, hv⟩ := N.onto hy
    refine ⟨joinVec (fun _ : Fin 1 => c) v, M.inj ?_⟩
    rw [sumMap_join, M.add, heg, hv, hx]
    unfold f
    rw [M.smul, he]
  exact ((hf.orthSum hg hp).equivAt hs (zeroInt _)).equiv.symm

end ScaledModel

namespace ModCode.IsCode

theorem exists_kernel (hE : E.IsCode) (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2 = 1) :
    ∃ V : IntLattice (n-1), Nonempty (ScaledModel E.K V) := by
  have hint {x y : IntVec n} (hx : E.K x) (hy : E.K y) : (n : Int) ∣ dotI x y :=
    hE.L_integral hn hm hodd (K_iff.mp hx).1 (K_iff.mp hy).1
  obtain ⟨s, V, N, _, _⟩ := ScaledModel.exists_model E.K_subgroup (by omega) hint
  have hr := ((hE.model hn hm hodd).split_K N hE (by omega)).1.rank_eq
  have hs : s = n-1 := by omega
  subst s
  exact ⟨V, ⟨N⟩⟩

noncomputable def kernel (hE : E.IsCode) (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2 = 1) :
    IntLattice (n-1) := choose (hE.exists_kernel hn hm hodd)

noncomputable def kernelModel (hE : E.IsCode) (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2 = 1) :
    ScaledModel E.K (hE.kernel hn hm hodd) := choice (choose_spec (hE.exists_kernel hn hm hodd))

theorem lattice_split (hE : E.IsCode) (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2 = 1) :
    LatticeEquiv (hE.lattice hn hm hodd) (orthSum (stdLattice 1) (hE.kernel hn hm hodd)) :=
  ((hE.model hn hm hodd).split_K (hE.kernelModel hn hm hodd) hE (by omega)).1

theorem reduced_equiv (hE : E.IsCode) (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2 = 1) :
    LatticeEquiv (hE.lattice hn hm hodd).reducedLattice (hE.kernel hn hm hodd).reducedLattice :=
  ((hE.model hn hm hodd).split_K (hE.kernelModel hn hm hodd) hE (by omega)).2

theorem kernel_unimodular (hE : E.IsCode) (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2 = 1) :
    (hE.kernel hn hm hodd).IsUnimodular :=
  ((IntLattice.isUnimodular_orthSum _ _).mp
    ((hE.lattice_split hn hm hodd).isUnimodular_iff.mp (hE.lattice_unimodular hn hm hodd))).2

theorem kernel_reducedRank (hE : E.IsCode) (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2 = 1) :
    (hE.kernel hn hm hodd).reducedRank = E.r :=
  (hE.reduced_equiv hn hm hodd).rank_eq.symm.trans (hE.lattice_reducedRank hn hm hodd)

theorem kernel_unit_count (hE : E.IsCode) (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2 = 1) :
    (hE.kernel hn hm hodd).unitLinesList.length + 1 = E.t := by
  have h := (hE.kernel hn hm hodd).unitLinesList_length_add_reducedRank
  rw [hE.kernel_reducedRank hn hm hodd] at h
  have := hE.t_add_r hn hm hodd
  omega

theorem kernel_charMin (hE : E.IsCode) (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2 = 1) :
    (hE.kernel hn hm hodd).charMin = 4*(E.mu : Rat) / m - 1 := by
  have h := (hE.lattice_split hn hm hodd).charMin_eq
  rw [hE.lattice_charMin hn hm hodd, IntLattice.charMin_orthSum, IntLattice.charMin_stdLattice] at h
  rw [h]
  change _ = (1 : Rat) + _ - 1
  grind

theorem kernel_charMin_add (hE : E.IsCode) (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2 = 1) :
    (hE.kernel hn hm hodd).charMin + 8*(E.d : Rat) = (n : Rat) - 1 := by
  have h := hE.lattice_charMin_add hn hm hodd
  rw [hE.lattice_charMin hn hm hodd] at h
  rw [hE.kernel_charMin hn hm hodd]
  grind

end ModCode.IsCode

end FJ.Combinatorics.PartialHadamards
