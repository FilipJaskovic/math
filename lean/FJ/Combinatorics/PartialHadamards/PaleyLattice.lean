import FJ.Combinatorics.PartialHadamards.PaleyCertificate
import FJ.Combinatorics.PartialHadamards.RecognizeLoss
import FJ.Combinatorics.PartialHadamards.SignsMinimum

/-!
# The modified frame on the orthogonal sum

Coordinates in the last summand are stored in the shorter Leech model's
integral basis. The doubled coordinate map recovers the rows of the
printed matrix exactly.
-/

namespace FJ.Combinatorics.PartialHadamards.Paley

open FJ.Lattices.LongShadows
open IntLattice (stdLattice O23 O23_W joinVec)
open IntLattice.Model (loc)
open Transfer (left right left_join right_join)

/-- The five orthogonal unit lines and the reduced summand. -/
noncomputable def U : IntLattice 28 := (stdLattice 5).orthSum O23

def axis (i : Fin 5) : IntVec 28 := joinVec (unitInt i) (zeroInt 23)

theorem axis_dot (i : Fin 5) (x : IntVec 5) (y : IntVec 23) :
    U.dotI (axis i) (joinVec x y) = x i := by
  rw [U, axis, IntLattice.dotI_join, O23.dotI_zero_left, Int.add_zero,
    IntLattice.dotI_comm, IntLattice.dotI_stdLattice_unit]

theorem axis_unit (i : Fin 5) : U.IsUnit (axis i) := by
  change U.dotI (axis i) (joinVec (unitInt i) (zeroInt 23)) = 1
  rw [axis_dot]; simp [unitInt]

theorem min_perp (v : IntVec 28) (h : ∀ i, U.dotI (axis i) v = 0) :
    U.normI v = 0 ∨ 3 ≤ U.normI v := by
  obtain ⟨x, y, rfl⟩ := Transfer.split_join (k := 5) (l := 23) v
  have he : x = zeroInt 5 := funext fun i => (axis_dot i x y).symm.trans (h i)
  rw [U, IntLattice.normI_join, he, IntLattice.normI_zeroInt, Int.zero_add]
  by_cases hy : y = zeroInt 23
  · exact Or.inl (hy ▸ O23.normI_zeroInt)
  · exact Or.inr (IntLattice.O23_min y hy)

theorem no_roots (z : IntVec U.reducedRank) : U.reducedLattice.normI z ≠ 2 := by
  have h := (U.reducedInclusion_range _).mpr ⟨z, rfl⟩
  have hb := min_perp (U.reducedInclusion z) (fun i => h _ (axis_unit i))
  rw [U.reducedInclusion_dot.norm] at hb
  omega

theorem charMin_U : U.charMin = 20 := by
  rw [U, IntLattice.charMin_orthSum, IntLattice.charMin_stdLattice, IntLattice.O23_charMin]
  grind

private theorem right_exists (j : Fin 28) :
    ∃ v, loc v = smulInt 2 (fun i => R i j) ∧ IntLattice.SameMod2 O23_W v :=
  IntLattice.Model.char_of_test (R_block j)

private noncomputable def rightCol (j : Fin 28) := Classical.choose (right_exists j)

private theorem loc_rightCol (j : Fin 28) : loc (rightCol j) = smulInt 2 (fun i => R i j) :=
  (Classical.choose_spec (right_exists j)).1

private theorem char_rightCol (j : Fin 28) : O23.IsCharCovector (ofInt (rightCol j)) := by
  have h : IntLattice.SameMod2 O23_W (rightCol j) := (Classical.choose_spec (right_exists j)).2
  obtain ⟨p, hp⟩ := h
  refine ⟨fun x => ⟨_, O23.dotQ_ofInt _ _⟩, fun x => ?_⟩
  obtain ⟨t, ht⟩ := IntLattice.O23_W_char.2 x
  refine ⟨t - O23.dotI p x, ?_⟩
  rw [hp, O23.dotQ_ofInt, O23.dotI_sub_left, O23.dotI_smul_left, Rat.intCast_sub,
    Rat.intCast_mul, Rat.intCast_sub]
  rw [O23.dotQ_ofInt] at ht
  grind

private theorem sign_char {n : Nat} {x : IntVec n} (h : IsSign x) :
    (stdLattice n).IsCharCovector (ofInt x) := by
  refine (IntLattice.isCharCovector_stdLattice _).mpr ⟨x, rfl, ?_⟩
  intro i
  rcases h i with h | h <;> rw [h] <;> decide

private noncomputable def column (j : Fin 28) : IntVec 28 :=
  joinVec (fun i => A i j) (rightCol j)

private theorem column_characteristic (j : Fin 28) : U.IsCharCovector (ofInt (column j)) := by
  rw [U, column, IntLattice.ofInt_join, IntLattice.isCharCovector_join]
  exact ⟨sign_char (fun i => A_sign i j), char_rightCol j⟩

private noncomputable def twice (x : IntVec 28) : IntVec 28 :=
  joinVec (smulInt 2 (left (k := 5) (l := 23) x)) (loc (right (k := 5) (l := 23) x))

private theorem twice_dot (x y : IntVec 28) : dotI (twice x) (twice y) = 4 * U.dotI x y := by
  have split (p q : IntVec 28) :
      dotI p q = dotI (left (k := 5) (l := 23) p) (left (k := 5) (l := 23) q) +
        dotI (right (k := 5) (l := 23) p) (right (k := 5) (l := 23) q) :=
    IntLattice.sumFinInt_split (m₁ := 5) (m₂ := 23) fun i => p i * q i
  have hd (p q : IntVec 23) : dotI (loc p) (loc q) = 4 * O23.dotI p q := IntLattice.O23_dot p q
  rw [split, U, IntLattice.dotI_orthSum]
  simp only [twice, joinVec, left_join, right_join, dotI_smul_left, dotI_smul_right,
    hd, IntLattice.dotI_stdLattice]
  unfold dotI
  omega

private theorem twice_contains (i : Fin 28) : ∃ x, twice x = smulInt 4 (unitInt i) := by
  let z := unitInt i
  obtain ⟨y, hy⟩ := (IntLattice.Model.loc_iff _).mp
    (IntLattice.Model.block_four (right (k := 5) (l := 23) z))
  refine ⟨joinVec (smulInt 2 (left (k := 5) (l := 23) z)) y, ?_⟩
  apply Transfer.join_ext (k := 5) (l := 23)
  · simp only [twice, joinVec, left_join]
    funext j
    simp only [left, smulInt, z]
    omega
  · simp only [twice, joinVec, right_join]
    exact hy.symm

private theorem twice_column (j : Fin 28) : twice (column j) = smulInt 2 (fun i => M i j) := by
  apply Transfer.join_ext (k := 5) (l := 23)
  · simp only [twice, column, joinVec, left_join]
    funext i
    change 2 * A i j = 2 * M ⟨i.val, by omega⟩ j
    rw [M_first]
  · simp only [twice, column, joinVec, right_join, loc_rightCol]
    funext i
    change 2 * R i j = 2 * M ⟨5+i.val, by omega⟩ j
    rw [M_last]

private theorem column_dot (i j : Fin 28) :
    U.dotI (column i) (column j) = if i = j then 28 else 0 := by
  have he := twice_dot (column i) (column j)
  rw [twice_column, twice_column, dotI_smul_left, dotI_smul_right, M_columns] at he
  omega

/-- The modified characteristic frame. -/
noncomputable def frame : CharacteristicFrame U where
  unimodular := (IntLattice.isUnimodular_stdLattice 5).orthSum IntLattice.O23_unimodular
  col := column
  orth := column_dot
  char := column_characteristic
  e := axis 0
  unit := axis_unit 0
  normalized j := (axis_dot _ _ _).trans (congrFun A_first j)

/-- The ordinary Paley frame. -/
def ordinary : CharacteristicFrame (stdLattice 28) where
  unimodular := IntLattice.isUnimodular_stdLattice _
  col j i := H₀ i j
  orth i j := (dotI_std _ _).symm.trans (H₀_columns i j)
  char j := sign_char (fun i => H₀_sign i j)
  e := unitInt 0
  unit := by
    rw [IntLattice.IsUnit, IntLattice.normI_as_dotI, IntLattice.dotI_stdLattice_unit]
    simp [unitInt]
  normalized j := by
    rw [IntLattice.dotI_comm, IntLattice.dotI_stdLattice_unit]
    exact congrFun H₀_first_row j

theorem frame_coordinates (i : Fin 5) : frame.coordinates (axis i) = A i :=
  funext fun j => axis_dot i (fun k => A k j) (rightCol j)

theorem frame_span : frame.code 7 = rowSpan 7 ((List.finRange 28).map M) :=
  frame.code_eq_rowSpan (by decide) M twice twice_dot twice_contains twice_column

theorem ordinary_span : ordinary.code 7 = rowSpan 7 ((List.finRange 28).map H₀) := by
  apply ordinary.code_eq_rowSpan (by decide) H₀ (smulInt 2)
  · intro x y; rw [dotI_smul_left, dotI_smul_right, dotI_std]; omega
  · intro i
    refine ⟨smulInt 2 (unitInt i), ?_⟩
    funext j; simp only [smulInt]; omega
  · intro j; rfl

end FJ.Combinatorics.PartialHadamards.Paley
