import FJ.Combinatorics.PartialHadamards.EvenLattice
import FJ.Combinatorics.PartialHadamards.CodeRowsBasic

/-!
# Unit lines at arbitrary modulus

Select the negative-coordinate indicator and normalize the orientation at
the first coordinate. This gives one counted row per unit line.
-/

namespace FJ.Combinatorics.PartialHadamards

open FJ.Lattices.LongShadows

variable {m n r : Nat} {E : ModCode m n} {U : IntLattice r} {x y : IntVec n}

theorem IsAdmissibleRow.mem_LA (hx : IsAdmissibleRow E x) (hn : n = 4*m) : E.LA x := by
  have hs := hx.2.1.halfMinus_sum
  have hD : E.DA (halfMinus x) := by
    refine ⟨hx.1, ?_⟩
    rcases hx.2.2 with he | rfl | rfl
    · exact ⟨1, by omega⟩
    · rw [sum_ones] at hs
      exact ⟨0, by omega⟩
    · unfold negInt at hs ⊢
      rw [sumFinInt_neg, sum_ones] at hs
      exact ⟨2, by omega⟩
  refine ⟨1, _, E.DA_subgroup.neg_mem hD, ?_⟩
  funext i
  have := hx.2.1 i
  simp only [addInt, smulInt, negInt, ones, halfMinus]
  omega

theorem ModCode.IsAdmissible.halfMinus_mem (hE : E.IsAdmissible) (hn : n = 4*m)
    (hm : 0 < m) (hx : E.LA x) (hd : dotI x x = n) : halfMinus x ∈ E := by
  have hp := hE.norm_parity hn hm hx (t := 1) (by rw [hd, Int.mul_one]) ⟨0, by omega⟩
  obtain ⟨c, a, ha, rfl⟩ := hx
  rw [show halfMinus (addInt (smulInt c (ones n)) (smulInt 2 a)) =
      subInt (smulInt ((1-c)/2) (ones n)) a by
    funext j
    simp only [halfMinus, addInt, smulInt, ones, subInt] at hp ⊢
    omega]
  exact E.sub_mem (E.smul_mem _ hE.code.ones_mem) ha.1

namespace ScaledModel

variable (M : ScaledModel E.LA U)

/-- A vector in the model is a unit if and only if its coordinates form
one of the counted signs, with either orientation. -/
theorem row_iffA (M : ScaledModel E.LA U) (hE : E.IsAdmissible)
    (hn : n = 4*m) (hm : 0 < m) (v : IntVec r) :
    IsAdmissibleRow E (M.vec v) ↔ U.IsUnit v := by
  have hnpos : 0 < n := by omega
  constructor
  · intro h
    exact (M.isUnit_iff hnpos v).mpr h.2.1.dot_self
  · intro hv
    have hsq := (M.isUnit_iff hnpos v).mp hv
    have hp : ∀ i, M.vec v i % 2 = 1 := fun i =>
      (hE.norm_parity hn hm (M.mem v) (M.norm v) i).symm.trans
        (by rw [show U.normI v = 1 from hv]; rfl)
    refine ⟨hE.halfMinus_mem hn hm (M.mem v) hsq, isSign_of_odd_of_dot_self hp hsq, ?_⟩
    obtain ⟨w, hw⟩ := M.onto E.ones_mem_LA
    have hw1 : U.IsUnit w := by
      rw [M.isUnit_iff hnpos, hw, dotI_ones_left, sum_ones]
    by_cases h : v = w
    · exact Or.inr (Or.inl (h ▸ hw))
    by_cases h' : v = negInt w
    · exact Or.inr (Or.inr (by rw [h', M.neg, hw]))
    left
    rw [← dotI_ones_right, ← hw, M.dot, U.unit_orth hv hw1 h h', Int.mul_zero]

/-- Passing between a counted sign and the unit giving it needs no
choice of a line orientation. -/
theorem exists_unitA (M : ScaledModel E.LA U) (hn : n = 4*m) (hm : 0 < m) (hx : IsAdmissibleRow E x) :
    ∃ v, M.vec v = x ∧ U.IsUnit v := by
  obtain ⟨v, hv⟩ := M.onto (hx.mem_LA hn)
  exact ⟨v, hv, (M.isUnit_iff (by omega) v).mpr (by rw [hv, hx.2.1.dot_self])⟩

theorem orthA (M : ScaledModel E.LA U) (hn : n = 4*m) (hm : 0 < m) (hx : IsAdmissibleRow E x) (hy : IsAdmissibleRow E y)
    (hxy : x ≠ y) (hneg : x ≠ negInt y) : dotI x y = 0 := by
  obtain ⟨u, rfl, hu⟩ := M.exists_unitA hn hm hx
  obtain ⟨v, rfl, hv⟩ := M.exists_unitA hn hm hy
  have hne : u ≠ v := fun h => hxy (congrArg M.vec h)
  have hn' : u ≠ negInt v := fun h => hneg ((congrArg M.vec h).trans (M.neg v))
  rw [M.dot, U.unit_orth hu hv hne hn', Int.mul_zero]



/-- The images of all unit lines, oriented as the normalized rows,
have the same underlying set as the counted rows. -/
theorem unit_rowsA (M : ScaledModel E.LA U) (hE : E.IsAdmissible)
    (hn : n = 4*m) (hm : 0 < m) :
    let l := U.unitLinesList.map fun u => orient (M.vec u)
    l.Nodup ∧ (∀ x, x ∈ l ↔ x ∈ rowsAdmissible E) := by
  obtain ⟨hunit, horth, hfull⟩ := U.unitLinesList_spec
  have hrow (u) (hu : u ∈ U.unitLinesList) : IsAdmissibleRow E (M.vec u) :=
    (M.row_iffA hE hn hm u).mpr (hunit u hu)
  constructor
  · apply List.pairwise_map.mpr
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij he
    have h := horth ⟨i, hi⟩ ⟨j, hj⟩ (fun h => (Nat.ne_of_lt hij) (congrArg Fin.val h))
    simp only [List.get_eq_getElem] at h
    have h0 := orient_orth (show dotI (M.vec U.unitLinesList[i]) (M.vec U.unitLinesList[j]) = 0 by
      rw [M.dot, h, Int.mul_zero])
    have hs := (mem_rowsAdmissible.mp ((hrow _ (List.getElem_mem hj)).orient_mem hE.code.ones_mem)).1.2.1.dot_self
    rw [he, hs] at h0
    omega
  · intro x
    constructor
    · intro hx
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
      exact (hrow u hu).orient_mem hE.code.ones_mem
    · intro hx
      obtain ⟨hr, hnorm⟩ := mem_rowsAdmissible.mp hx
      obtain ⟨v, hv, hv1⟩ := M.exists_unitA hn hm hr
      obtain ⟨u, hu, he⟩ := hfull v hv1
      refine List.mem_map.mpr ⟨u, hu, ?_⟩
      rcases he with rfl | rfl
      · rw [hv, hnorm.orient_eq]
      · rw [M.neg] at hv
        have hux : M.vec u = negInt x := by
          rw [← hv]
          funext i
          simp [negInt]
        rw [hux, hnorm.orient_neg_eq (by omega)]

theorem count_unitsA (M : ScaledModel E.LA U) (hE : E.IsAdmissible)
    (hn : n = 4*m) (hm : 0 < m) :
    E.tA + U.reducedRank = r := by
  obtain ⟨hnd, hmem⟩ := M.unit_rowsA hE hn hm
  have hlen : E.tA = U.unitLinesList.length := by
    unfold ModCode.tA
    rw [← List.length_map (fun u => orient (M.vec u))]
    exact Nat.le_antisymm ((rowsAdmissible_nodup E).length_le_of_subset (fun _ hx => (hmem _).mpr hx))
      (hnd.length_le_of_subset (fun _ hx => (hmem _).mp hx))
  rw [hlen, U.unitLinesList_length_add_reducedRank]

theorem reducedRankA {U : IntLattice n} (M : ScaledModel E.LA U) (hE : E.IsAdmissible)
    (hn : n = 4*m) (hm : 0 < m) : U.reducedRank = E.rA := by
  have := M.count_unitsA hE hn hm
  unfold ModCode.rA
  omega

end ScaledModel

namespace ModCode.IsAdmissible

theorem rows_orth (hE : E.IsAdmissible) (hn : n = 4*m) (hm : 0 < m)
    {x y : IntVec n} (hx : x ∈ rowsAdmissible E) (hy : y ∈ rowsAdmissible E) (hne : x ≠ y) : dotI x y = 0 := by
  obtain ⟨hx', hnx⟩ := mem_rowsAdmissible.mp hx
  obtain ⟨hy', hny⟩ := mem_rowsAdmissible.mp hy
  exact (hE.model hn hm).orthA hn hm hx' hy' hne (hnx.ne_neg hny (by omega))

theorem t_le (hE : E.IsAdmissible) (hn : n = 4*m) (hm : 0 < m) : E.tA ≤ n := by
  have := (hE.model hn hm).count_unitsA hE hn hm
  omega

theorem t_add_r (hE : E.IsAdmissible) (hn : n = 4*m) (hm : 0 < m) :
    E.tA + E.rA = n := by
  have := hE.t_le hn hm
  unfold ModCode.rA
  omega

theorem lattice_reducedRank (hE : E.IsAdmissible) (hn : n = 4*m) (hm : 0 < m) :
    (hE.lattice hn hm).reducedRank = E.rA :=
  (hE.model hn hm).reducedRankA hE hn hm

theorem partial_rows (hE : E.IsAdmissible) (hn : n = 4*m) (hm : 0 < m) :
    IsPartialHadamard (rowsAdmissible E) := by
  refine ⟨fun _ hx => (mem_rowsAdmissible.mp hx).1.2.1, ?_⟩
  exact List.Pairwise.imp_of_mem (fun hx hy hne => hE.rows_orth hn hm hx hy hne)
    (rowsAdmissible_nodup E)

end ModCode.IsAdmissible
end FJ.Combinatorics.PartialHadamards
