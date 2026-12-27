import FJ.CodingTheory.BinaryShadows.RootExtensionBasic

/-!
# Splitting the unit lines

The model `reducedLattice` uses coordinates on which every unit vanishes.
To see that these give the entire orthogonal complement, reflect each
unit in a coordinate hyperplane. This reflection changes the unit by
an element of the root lattice.
-/

namespace FJ.BinaryShadows

open Classical
noncomputable section

variable {n : Nat} {L : IntVec n → Prop}

/-- The orthogonal complement inside the lattice of the span of its units. -/
def UnitComplement (L : IntVec n → Prop) (x : IntVec n) : Prop :=
  L x ∧ ∀ u, LatticeUnit L u → dotInt u x = 0

private theorem unit_reflect (hL : IntegralRootFrame L) {u : IntVec n}
    (hu : LatticeUnit L u) (i : Fin n) :
    LatticeUnit L (subInt u (scaleInt 2 (scaleInt (u i) (unitInt i)))) := by
  let a := scaleInt 2 (scaleInt (u i) (unitInt i))
  have ha (v : IntVec n) : dotInt a v = 2 * (u i * v i) := by
    unfold a
    rw [dotInt_scale_left, dotInt_scale_left, dotInt_unit_left]
  refine ⟨hL.sub_mem hu.1 (hL.two_mem _), ?_⟩
  change dotInt (subInt u a) (subInt u a) = 2
  have he : subInt u a i = -(u i) := by simp [subInt, a, scaleInt, unitInt]; omega
  rw [dotInt_sub_left, dotInt_comm u, dotInt_sub_left, ha, ha, he, Int.mul_neg, hu.2]
  omega

theorem IntegralRootFrame.orthogonal_units_iff (hL : IntegralRootFrame L) (x : IntVec n) :
    (∀ u, LatticeUnit L u → dotInt u x = 0) ↔
      ∀ i, i ∉ nonUnitIdx L → x i = 0 := by
  constructor
  · intro h i hi
    apply Classical.byContradiction
    intro hx
    apply hi
    apply mem_indices.mpr
    intro u hu
    have e := h _ (unit_reflect hL hu i)
    rw [dotInt_sub_left, h u hu, dotInt_scale_left, dotInt_scale_left, dotInt_unit_left] at e
    have h0 : u i * x i = 0 := by omega
    exact (Int.mul_eq_zero.mp h0).resolve_right hx
  · intro h u hu
    rw [dotInt, ← listSumInt_map_zero (List.finRange n)]
    congr 1
    apply List.map_congr_left
    intro i _
    by_cases hi : i ∈ nonUnitIdx L
    · rw [(mem_indices.mp hi) u hu, Int.zero_mul]
    · rw [h i hi, Int.mul_zero]

private def nonUnitPos (L : IntVec n → Prop) (j : Fin (reducedLatticeRank L)) : Fin n :=
  (nonUnitIdx L)[j.val]'j.isLt

private def restrictNonUnit (L : IntVec n → Prop) (x : IntVec n) : IntVec (reducedLatticeRank L) :=
  fun j => x (nonUnitPos L j)

private theorem embed_at_pos (L : IntVec n → Prop) (z : IntVec (reducedLatticeRank L))
    (j : Fin (reducedLatticeRank L)) : embedNonUnit L z (nonUnitPos L j) = z j := by
  have hm : nonUnitPos L j ∈ nonUnitIdx L := List.getElem_mem j.isLt
  have hnd : (nonUnitIdx L).Nodup := nodup_indices _
  rw [embedNonUnit, dif_pos hm]
  exact congrArg z (Fin.ext (hnd.idxOf_getElem j.val j.isLt))

private theorem embed_on_complement (hL : IntegralRootFrame L) {x : IntVec n}
    (hx : UnitComplement L x) : embedNonUnit L (restrictNonUnit L x) = x := by
  funext i
  by_cases hi : i ∈ nonUnitIdx L
  · rw [embedNonUnit, dif_pos hi]
    exact congrArg x (List.getElem_idxOf (List.idxOf_lt_length_of_mem hi))
  · rw [embedNonUnit, dif_neg hi]
    exact ((hL.orthogonal_units_iff x).mp hx.2 i hi).symm

theorem embedNonUnit_dot (L : IntVec n → Prop) (u v : IntVec (reducedLatticeRank L)) :
    dotInt (embedNonUnit L u) (embedNonUnit L v) = dotInt u v := by
  let p := fun i => decide (i ∈ nonUnitIdx L)
  let f := fun i => embedNonUnit L u i * embedNonUnit L v i
  have he : (List.finRange n).filter p = nonUnitIdx L := by
    apply List.filter_congr
    intro i _
    exact decide_eq_decide.mpr mem_indices
  have hz : listSumInt (((List.finRange n).filter fun i => !p i).map f) = 0 := by
    rw [← listSumInt_map_zero ((List.finRange n).filter fun i => !p i)]
    congr 1
    apply List.map_congr_left
    intro i hi
    have hn : i ∉ nonUnitIdx L := by simpa [p] using (List.mem_filter.mp hi).2
    simp [f, embedNonUnit, hn]
  have hp : (List.finRange (reducedLatticeRank L)).map (nonUnitPos L) = nonUnitIdx L := by
    rw [List.finRange, List.map_ofFn]
    exact List.ofFn_getElem
  change listSumInt ((List.finRange n).map f) = _
  rw [listSumInt_filter_split _ p f, hz, Int.add_zero, he, ← hp, List.map_map, dotInt]
  congr 1
  apply List.map_congr_left
  intro j _
  simp [Function.comp_apply, f, embed_at_pos]

/-- The canonical embedding of the reduced lattice is an isometry onto the
orthogonal complement of all lattice units in the original coordinates. -/
theorem IntegralRootFrame.unit_complement (hL : IntegralRootFrame L) :
    LatticeEquiv (reducedLattice L) (UnitComplement L) := by
  refine ⟨embedNonUnit L, restrictNonUnit L, ?_, ?_, ?_, ?_, ?_, fun u v _ _ =>
    embedNonUnit_dot L u v⟩
  · intro u hu
    exact ⟨hu, (hL.orthogonal_units_iff _).mpr fun i hi => by simp [embedNonUnit, hi]⟩
  · intro x hx
    unfold reducedLattice
    rw [embed_on_complement hL hx]
    exact hx.1
  · intro u _
    exact funext (embed_at_pos L u)
  · exact fun _ hx => embed_on_complement hL hx
  · intro u v _ _
    funext i
    by_cases hi : i ∈ nonUnitIdx L <;> simp [addInt, embedNonUnit, hi]

/-! ### The integral direct sum -/

/-- The integral span of the unit vectors. -/
inductive UnitSpan (L : IntVec n → Prop) : IntVec n → Prop
  | zero : UnitSpan L (zeroInt n)
  | step {z u} (hz : UnitSpan L z) (hu : LatticeUnit L u) (k : Int) :
      UnitSpan L (addInt z (scaleInt k u))

theorem IntegralRootFrame.scale_mem (hL : IntegralRootFrame L) {u : IntVec n}
    (hu : L u) (k : Int) : L (scaleInt k u) := by
  have he := hL.two_mem (scaleInt (k / 2) u)
  by_cases hk : k % 2 = 0
  · have e : scaleInt k u = scaleInt 2 (scaleInt (k / 2) u) := by
      funext i
      unfold scaleInt
      rw [← Int.mul_assoc, show 2 * (k / 2) = k by omega]
    exact e.symm ▸ he
  · have e : scaleInt k u = addInt u (scaleInt 2 (scaleInt (k / 2) u)) := by
      funext i
      unfold addInt scaleInt
      rw [← Int.mul_assoc, show 2 * (k / 2) = k - 1 by omega, Int.sub_mul, Int.one_mul]
      omega
    exact e.symm ▸ hL.add_mem hu he

theorem UnitSpan.mem {z : IntVec n} (hz : UnitSpan L z) (hL : IntegralRootFrame L) : L z := by
  induction hz with
  | zero => exact hL.zero_mem
  | step _ hu k ih => exact hL.add_mem ih (hL.scale_mem hu.1 k)

theorem UnitSpan.zero_at {z : IntVec n} (hz : UnitSpan L z) {i : Fin n}
    (hi : i ∈ nonUnitIdx L) : z i = 0 := by
  induction hz with
  | zero => rfl
  | step _ hu _ ih => simp [addInt, scaleInt, ih, (mem_indices.mp hi) _ hu]

theorem UnitSpan.orthogonal {z y : IntVec n} (hz : UnitSpan L z)
    (hy : UnitComplement L y) : dotInt z y = 0 := by
  induction hz with
  | zero => simp [dotInt, zeroInt, listSumInt_map_zero]
  | @step z u _ hu k ih =>
    have e : dotInt (addInt z (scaleInt k u)) y = dotInt z y + dotInt (scaleInt k u) y := by
      unfold dotInt
      rw [← listSumInt_map_add]
      congr 1
      apply List.map_congr_left
      intro i _
      exact Int.add_mul _ _ _
    rw [e, ih, dotInt_scale_left, hy.2 u hu, Int.mul_zero, Int.add_zero]

namespace IntegralRootFrame

/-- Subtracting the integral projection onto a unit strictly lowers the
norm whenever the pairing is nonzero. -/
private theorem remove_unit {x u : IntVec n} (hu : dotInt u u = 2)
    {k : Int} (hk : dotInt u x = 2 * k) (hne : k ≠ 0) :
    (dotInt (subInt x (scaleInt k u)) (subInt x (scaleInt k u))).toNat <
      (dotInt x x).toNat := by
  have hd : dotInt (subInt x (scaleInt k u)) (subInt x (scaleInt k u)) =
      dotInt x x - 2 * (k * k) := by
    rw [dotInt_sub_left, dotInt_comm x, dotInt_sub_left, dotInt_scale_left, dotInt_scale_left,
      dotInt_comm u (subInt x (scaleInt k u)), dotInt_sub_left, dotInt_scale_left,
      dotInt_comm x u, hu, hk]
    grind
  have hk0 : 0 ≤ k * k := by simpa [Int.pow_succ] using Int.sq_nonneg k
  have hkp : k * k ≠ 0 := fun h => (Int.mul_eq_zero.mp h).elim hne hne
  have := dotInt_self_ge_weight (subInt x (scaleInt k u))
  omega

theorem split_units (hL : IntegralRootFrame L) {x : IntVec n} (hx : L x) :
    ∃ y z, UnitComplement L y ∧ UnitSpan L z ∧ x = addInt y z := by
  induction he : (dotInt x x).toNat using Nat.strongRecOn generalizing x with
  | ind s ih =>
    by_cases h : ∀ u, LatticeUnit L u → dotInt u x = 0
    · exact ⟨x, zeroInt n, ⟨hx, h⟩, .zero, by funext i; simp [addInt, zeroInt]⟩
    have hex : ∃ u, LatticeUnit L u ∧ dotInt u x ≠ 0 :=
      Classical.byContradiction fun hn => h fun u hu =>
        Classical.byContradiction fun he => hn ⟨u, hu, he⟩
    obtain ⟨u, hu, hne⟩ := hex
    obtain ⟨k, hk⟩ := hL.integral hu.1 hx
    have hlt := remove_unit hu.2 hk (by omega)
    rw [he] at hlt
    obtain ⟨y, z, hy, hz, e⟩ := ih _ hlt (hL.sub_mem hx (hL.scale_mem hu.1 k)) rfl
    refine ⟨y, addInt z (scaleInt k u), hy, .step hz hu k, ?_⟩
    funext i
    have := congrFun e i
    unfold subInt addInt at this
    unfold addInt
    omega

theorem split_unique (hL : IntegralRootFrame L) {y z y' z' : IntVec n}
    (hy : UnitComplement L y) (hz : UnitSpan L z)
    (hy' : UnitComplement L y') (hz' : UnitSpan L z')
    (he : addInt y z = addInt y' z') : y = y' ∧ z = z' := by
  have h (i : Fin n) : y i = y' i ∧ z i = z' i := by
    have e := congrFun he i
    unfold addInt at e
    by_cases hi : i ∈ nonUnitIdx L
    · have := hz.zero_at hi
      have := hz'.zero_at hi
      omega
    · have := (hL.orthogonal_units_iff y).mp hy.2 i hi
      have := (hL.orthogonal_units_iff y').mp hy'.2 i hi
      omega
  exact ⟨funext fun i => (h i).1, funext fun i => (h i).2⟩

/-- Removing one coordinate cannot increase the squared length. -/
theorem coordinate_sq_le (x : IntVec n) (i : Fin n) : x i * x i ≤ dotInt x x := by
  let v := subInt x (scaleInt (x i) (unitInt i))
  have he : dotInt v v = dotInt x x - x i * x i := by
    unfold v
    rw [dotInt_sub_left, dotInt_comm x, dotInt_sub_left, dotInt_scale_left,
      dotInt_unit_left, dotInt_scale_left, dotInt_unit_left]
    simp [subInt, scaleInt, unitInt]
  have := dotInt_self_ge_weight v
  omega

/-- Distinct unit lines in an integral lattice are orthogonal. -/
theorem unit_lines (hL : IntegralRootFrame L) {u v : IntVec n}
    (hu : LatticeUnit L u) (hv : LatticeUnit L v) :
    dotInt u v = 0 ∨ v = u ∨ v = scaleInt (-1) u := by
  by_cases h : dotInt u v = 0
  · exact Or.inl h
  obtain ⟨k, hk⟩ := hL.integral hu.1 hv.1
  let w := subInt v (scaleInt k u)
  have hw : L w := hL.sub_mem hv.1 (hL.scale_mem hu.1 k)
  have hz : dotInt w w = 0 := by
    have hlt : (dotInt w w).toNat < (dotInt v v).toNat := remove_unit hu.2 hk (by omega)
    have := hL.integral hw hw
    have := dotInt_self_ge_weight w
    rw [hv.2] at hlt
    omega
  have he : v = scaleInt k u := by
    funext i
    have := coordinate_sq_le w i
    have hnn : 0 ≤ w i * w i := by simpa [Int.pow_succ] using Int.sq_nonneg (w i)
    have h0 : w i * w i = 0 := by omega
    have hwi := (Int.mul_eq_zero.mp h0).elim id id
    unfold w subInt at hwi
    omega
  have hnorm := hv.2
  rw [he, dotInt_scale_left, dotInt_comm u, dotInt_scale_left, hu.2] at hnorm
  have hkk : (k - 1) * (k + 1) = 0 := by grind
  rcases Int.mul_eq_zero.mp hkk with h1 | h1
  · right; left
    rw [he, show k = 1 by omega]
    funext i
    simp [scaleInt]
  · right; right
    rwa [show (-1 : Int) = k by omega]

end IntegralRootFrame

end
end FJ.BinaryShadows
