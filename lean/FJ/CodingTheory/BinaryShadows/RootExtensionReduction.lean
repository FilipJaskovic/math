import FJ.CodingTheory.BinaryShadows.RootExtensionUnits
import FJ.CodingTheory.BinaryShadows.OrthogonalReduction

/-!
# Reduction and isometries of integral root frames

The coordinates occupied by unit vectors are exactly the repetition pairs.
Deleting them commutes with Construction A. The equality argument allows
any lattice isometry to a sum of Golay blocks, including one that changes
the chosen frame.
-/

namespace FJ.BinaryShadows

open Classical
noncomputable section

variable {n m : Nat} {L : IntVec n → Prop} {C : Code n}

/-- An even coordinate of a unit vanishes. Remove that coordinate and
use nonnegativity of the remaining sum of squares. -/
private theorem unit_zero_of_even {u : IntVec n} (hu : dotInt u u = 2)
    {i : Fin n} (hi : mod2 u i = false) : u i = 0 := by
  have := IntegralRootFrame.coordinate_sq_le u i
  have hnn : 0 ≤ u i * u i := by simpa [Int.pow_succ] using Int.sq_nonneg (u i)
  have heven : 2 ∣ u i := by
    simp [mod2] at hi
    exact Int.dvd_iff_emod_eq_zero.mpr hi
  have hd : 4 ∣ u i * u i := Int.mul_dvd_mul heven heven
  have h0 : u i * u i = 0 := by omega
  exact (Int.mul_eq_zero.mp h0).elim id id

namespace IntegralRootFrame

theorem nonUnitIdx_eq (hL : IntegralRootFrame L) :
    nonUnitIdx L = retainedIdx (codeOf L) := by
  unfold nonUnitIdx retainedIdx indices
  apply List.filter_congr
  intro i _
  apply decide_eq_decide.mpr
  constructor
  · intro hn c hc hw
    have he : dotInt (lift01 c) (lift01 c) = 2 := by rw [dotInt_lift01_self, hw]; rfl
    have hi := hn _ ⟨hc, he⟩
    cases hci : c i
    · rfl
    · simp [lift01, hci] at hi
  · intro hr u hu
    have hw : weight (mod2 u) = 2 := by
      have := dotInt_self_ge_weight u
      have := dotInt_self_mod4 u
      have := hu.2
      omega
    exact unit_zero_of_even hu.2 (hr _ ((hL.mem_iff u).mp hu.1) hw)

theorem rank_eq (hL : IntegralRootFrame L) :
    reducedLatticeRank L = reducedLength (codeOf L) :=
  congrArg List.length hL.nonUnitIdx_eq

private def embedOn (I : List (Fin n)) (z : IntVec I.length) : IntVec n :=
  fun i => if hi : i ∈ I then z ⟨I.idxOf i, List.idxOf_lt_length_of_mem hi⟩ else 0

private def latticeOn (L : IntVec n → Prop) (I : List (Fin n)) : IntVec I.length → Prop :=
  fun z => L (embedOn I z)

private theorem restrict_embed (C : Code n) (z : IntVec (reducedLength C)) :
    restrictRetained C (mod2 (embedOn (retainedIdx C) z)) = mod2 z := by
  funext j
  have hm := retainedPos_mem C j
  have hj : (⟨(retainedIdx C).idxOf (retainedPos C j),
      List.idxOf_lt_length_of_mem hm⟩ : Fin (reducedLength C)) = j :=
    retainedPos_inj C (List.getElem_idxOf (List.idxOf_lt_length_of_mem hm))
  simp only [restrictRetained, mod2, embedOn, dif_pos hm]
  exact congrArg (mod2 z) hj

private theorem embed_restrict (C : Code n) {z : IntVec (reducedLength C)} {c : Word n}
    (he : mod2 z = restrictRetained C c) :
    mod2 (embedOn (retainedIdx C) z) = fun i => if i ∈ retainedIdx C then c i else false := by
  funext i
  by_cases hi : i ∈ retainedIdx C
  · let j : Fin (reducedLength C) := ⟨(retainedIdx C).idxOf i, List.idxOf_lt_length_of_mem hi⟩
    have hj : retainedPos C j = i := List.getElem_idxOf (List.idxOf_lt_length_of_mem hi)
    have h := congrFun he j
    rw [restrictRetained, hj] at h
    rw [if_pos hi]
    simp only [mod2, embedOn, dif_pos hi]
    exact h
  · simp [hi, mod2, embedOn]

private theorem latticeOn_retained (hL : IntegralRootFrame L) :
    latticeOn L (retainedIdx (codeOf L)) = ConstructionA (reducedCode (codeOf L)) := by
  funext z
  apply propext
  rw [latticeOn, hL.mem_iff]
  constructor
  · intro hz
    exact ⟨_, hz, (restrict_embed (codeOf L) z).symm⟩
  · rintro ⟨c, hc, he⟩
    rw [embed_restrict _ he]
    exact hL.selfOrthogonal.zero_deleted_mem hc

/-- After identifying the retained coordinates, the reduced lattice is
literally the Construction A lattice of the reduced code. -/
theorem reduction_iff (hL : IntegralRootFrame L)
    (P : ∀ r : Nat, (IntVec r → Prop) → Prop) :
    P _ (reducedLattice L) ↔ P _ (ConstructionA (reducedCode (codeOf L))) := by
  change P (nonUnitIdx L).length (latticeOn L (nonUnitIdx L)) ↔ _
  rw [hL.nonUnitIdx_eq, hL.latticeOn_retained]
  rfl

theorem reduced_integral (hL : IntegralRootFrame L) : IntegralRootFrame (reducedLattice L) :=
  (hL.reduction_iff (fun _ M => IntegralRootFrame M)).mpr
    (constructionA_integralRootFrame hL.selfOrthogonal.reduced)

theorem reduced_det (hL : IntegralRootFrame L) : rootFrameDet (reducedLattice L) = rootFrameDet L := by
  apply (hL.reduction_iff (fun _ M => rootFrameDet M = rootFrameDet L)).mpr
  rw [(constructionA_integralRootFrame hL.selfOrthogonal.reduced).det_eq,
    codeOf_constructionA, hL.selfOrthogonal.reduced_defect, hL.det_eq]

theorem reduced_unimodular_iff (hL : IntegralRootFrame L) :
    RootFrameLattice (reducedLattice L) ↔ RootFrameLattice L := by
  rw [hL.reduced_integral.unimodular_iff_det_one, hL.reduced_det, hL.unimodular_iff_det_one]

theorem reduced_no_units (hL : IntegralRootFrame L) :
    ∀ u, ¬ LatticeUnit (reducedLattice L) u := by
  apply (hL.reduction_iff (fun _ M => ∀ u, ¬ LatticeUnit M u)).mpr
  intro u hu
  apply hL.selfOrthogonal.reduced_no_pairs (mod2 u) hu.1
  have := dotInt_self_ge_weight u
  have := dotInt_self_mod4 u
  have := hu.2
  omega

theorem reduced_isometry (hL : IntegralRootFrame L) :
    LatticeEquiv (reducedLattice L) (ConstructionA (reducedCode (codeOf L))) := by
  apply (hL.reduction_iff (fun _ M => LatticeEquiv M (ConstructionA (reducedCode (codeOf L))))).mpr
  exact ⟨id, id, fun _ h => h, fun _ h => h, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩

end IntegralRootFrame

theorem constructionA_minimum_eq (hC : SelfOrthogonal C) {x : Word n}
    (hx : Shadow C x) (least : ∀ z, Shadow C z → weight x ≤ weight z) :
    rootFrameMinimum (ConstructionA C) = 2 * weight x := by
  apply (constructionA_integralRootFrame hC).minimum_eq
  · rwa [codeOf_constructionA]
  · rwa [codeOf_constructionA]

/-- Every removed unit line decreases the characteristic minimum by one. -/
theorem IntegralRootFrame.reduced_minimum (hL : IntegralRootFrame L) :
    reducedLatticeRank L + rootFrameMinimum L = n + rootFrameMinimum (reducedLattice L) := by
  apply (hL.reduction_iff (fun r M => r + rootFrameMinimum L = n + rootFrameMinimum M)).mpr
  have hc := hL.selfOrthogonal
  obtain ⟨x, hx, least⟩ := hc.minimum
  rw [hL.minimum_eq hx least, constructionA_minimum_eq hc.reduced (hc.reduced_shadow hx)
    (hc.reduced_shadow_min hx least)]
  exact hc.reduced_shadow_weight hx

theorem golayLatticeSum_minimum (k : Nat) :
    rootFrameMinimum (GolayLatticeSum k) = 14 * k := by
  obtain ⟨hl, x, hx, hw⟩ := golaySum_shadow_min k
  unfold GolayLatticeSum
  rw [constructionA_minimum_eq (golaySum_selfDual k).selfOrthogonal hx
    (by rw [hw]; exact hl)]
  omega

/-! ### Isometries need not preserve the chosen root frames -/

variable {M : IntVec m → Prop}

private theorem minimum_map_le (hL : IntegralRootFrame L) (hM : IntegralRootFrame M)
    (φ : IntVec n → IntVec m) (hf : ∀ u, L u → M (φ u))
    (hs : ∀ v, M v → ∃ u, L u ∧ φ u = v)
    (hd : ∀ u v, L u → L v → dotInt (φ u) (φ v) = dotInt u v) :
    rootFrameMinimum M ≤ rootFrameMinimum L := by
  obtain ⟨y, hy, he⟩ := hL.minimum_spec.attained
  have hc := (hL.characteristic_mem_iff y).mp hy
  have hφ : Characteristic M (φ y) := by
    refine ⟨hf y hc.1, ?_⟩
    intro v hv
    obtain ⟨u, hu, rfl⟩ := hs v hv
    rw [hd y u hc.1 hu, hd u u hu hu]
    exact hc.2 u hu
  have hl := hM.minimum_spec.lower _ ((hM.characteristic_mem_iff _).mpr hφ)
  rw [hd y y hc.1 hc.1, he] at hl
  omega

theorem LatticeEquiv.minimum_eq (e : LatticeEquiv L M)
    (hL : IntegralRootFrame L) (hM : IntegralRootFrame M) :
    rootFrameMinimum L = rootFrameMinimum M := by
  obtain ⟨φ, ψ, hf, hb, hba, hab, _, hd⟩ := e
  apply Nat.le_antisymm
  · apply minimum_map_le hM hL ψ hb (fun u hu => ⟨φ u, hf _ hu, hba _ hu⟩)
    intro u v hu hv
    rw [← hd _ _ (hb u hu) (hb v hv), hab u hu, hab v hv]
  · exact minimum_map_le hL hM φ hf (fun v hv => ⟨ψ v, hb _ hv, hab _ hv⟩) hd

/-- On a root-frame lattice every element of the dual doubles into the
lattice. Its doubled image under the isometry pairs evenly with the target,
so unimodularity there allows us to divide by two inside the target. -/
theorem LatticeEquiv.unimodular_left (e : LatticeEquiv L M)
    (hL : IntegralRootFrame L) (hM : RootFrameLattice M) : RootFrameLattice L := by
  obtain ⟨φ, ψ, _, hb, hba, hab, hadd, hd⟩ := e
  intro u
  refine ⟨fun hu _ hv => hL.integral hu hv, ?_⟩
  intro hu
  have hu2 := hL.two_mem u
  have h4 (v : IntVec m) (hv : M v) : 4 ∣ dotInt (φ (scaleInt 2 u)) v := by
    rw [← hab v hv, hd _ _ hu2 (hb v hv), dotInt_scale_left]
    have := hu _ (hb v hv)
    omega
  obtain ⟨w, hw⟩ := exists_half_of_root_pairings
    (fun i => h4 _ (hM.integralRootFrame.two_mem (unitInt i)))
  have hwm : M w := by
    apply (hM w).mpr
    intro v hv
    have := h4 v hv
    rw [hw, dotInt_scale_left] at this
    omega
  have hψ := hb w hwm
  have hsum : addInt (ψ w) (ψ w) = scaleInt 2 u := by
    calc
      _ = ψ (φ (addInt (ψ w) (ψ w))) := (hba _ (hL.add_mem hψ hψ)).symm
      _ = ψ (φ (scaleInt 2 u)) := by
        rw [hadd _ _ hψ hψ, hab w hwm, hw]
        congr 1
        funext i
        unfold addInt scaleInt
        omega
      _ = scaleInt 2 u := hba _ hu2
  have he : ψ w = u := by
    funext i
    have := congrFun hsum i
    unfold addInt scaleInt at this
    omega
  exact he ▸ hψ

theorem LatticeEquiv.unimodular_rank_eq (e : LatticeEquiv L M)
    (hL : RootFrameLattice L) (hM : RootFrameLattice M) : n = m := by
  rw [hL.integralRootFrame.constructionA_eq, hM.integralRootFrame.constructionA_eq] at e
  exact constructionA_rank_eq_of_equiv (rootFrame_eq_constructionA hL).2
    (rootFrame_eq_constructionA hM).2 e

/-- An isometry to the claimed reduction determines all three numerical invariants. -/
theorem IntegralRootFrame.golay_invariants (hL : IntegralRootFrame L) {k : Nat}
    (e : LatticeEquiv (reducedLattice L) (GolayLatticeSum k)) :
    RootFrameLattice L ∧ reducedLatticeRank L = 22 * k ∧ n = rootFrameMinimum L + 8 * k := by
  have hG := (golayLatticeSum_properties k).1
  have hR := e.unimodular_left hL.reduced_integral hG
  have hr := e.unimodular_rank_eq hR hG
  refine ⟨hL.reduced_unimodular_iff.mp hR, hr, ?_⟩
  have he := hL.reduced_minimum
  rw [e.minimum_eq hL.reduced_integral hG.integralRootFrame, golayLatticeSum_minimum] at he
  omega

end
end FJ.BinaryShadows
