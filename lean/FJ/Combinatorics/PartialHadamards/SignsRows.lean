import FJ.Combinatorics.PartialHadamards.SignsLattice

/-!
# Counted rows are exactly the unit lines

The coordinate map sends both orientations of every unit to signs. After
orienting each image at the first entry, the resulting list has no
repetitions and contains exactly the normalized rows of the code.
-/

namespace FJ.Combinatorics.PartialHadamards

open FJ.Lattices.LongShadows Classical

variable {m n r : Nat} {E : ModCode m n} {U : IntLattice r} {x y : IntVec n}

theorem odd_square_bound (x : IntVec n) (hodd : ∀ i, x i%2 = 1) :
    (n : Int) ≤ dotI x x ∧ (dotI x x = n → IsSign x) := by
  induction n with
  | zero => exact ⟨Int.le_refl _, fun _ i => Fin.elim0 i⟩
  | succ n ih =>
    let y : IntVec n := fun i => x i.succ
    obtain ⟨hle, heq⟩ := ih y (fun i => hodd i.succ)
    have hsplit : dotI x x = x 0 * x 0 + dotI y y := sumFinInt_succ _
    have hpos := int_sq_pos (show x 0 ≠ 0 by have := hodd 0; omega)
    refine ⟨by omega, fun h i => ?_⟩
    refine Fin.cases ?_ (fun j => heq (by omega) j) i
    have h1 : x 0 * x 0 = 1 := by omega
    have hz : (x 0 - 1) * (x 0 + 1) = 0 := by grind
    have := Int.mul_eq_zero.mp hz
    omega

theorem isSign_of_odd_of_dot_self (hodd : ∀ i, x i%2 = 1) (h : dotI x x = n) :
    IsSign x := (odd_square_bound x hodd).2 h

namespace ScaledModel

variable (M : ScaledModel E.L U)

/-- A vector in the model is a unit if and only if its coordinates form
one of the counted signs, with either orientation. -/
theorem row_iff (M : ScaledModel E.L U) (hE : E.IsCode)
    (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2 = 1) (v : IntVec r) :
    IsRow E (M.vec v) ↔ U.IsUnit v := by
  have hnpos : 0 < n := by omega
  constructor
  · intro h
    exact (M.isUnit_iff hnpos v).mpr h.2.1.dot_self
  · intro hv
    have hsq := (M.isUnit_iff hnpos v).mp hv
    have hp : ∀ i, M.vec v i % 2 = 1 := fun i =>
      (hE.norm_parity hn hm hodd (M.mem v) (M.norm v) i).symm.trans
        (by rw [show U.normI v = 1 from hv]; rfl)
    refine ⟨(M.mem v).1, isSign_of_odd_of_dot_self hp hsq, ?_⟩
    obtain ⟨w, hw⟩ := M.onto hE.ones_mem_L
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
theorem exists_unit (M : ScaledModel E.L U) (hn : 0 < n) (hx : IsRow E x) :
    ∃ v, M.vec v = x ∧ U.IsUnit v := by
  obtain ⟨v, hv⟩ := M.onto hx.mem_L
  exact ⟨v, hv, (M.isUnit_iff hn v).mpr (by rw [hv, hx.2.1.dot_self])⟩

theorem orth (M : ScaledModel E.L U) (hn : 0 < n) (hx : IsRow E x) (hy : IsRow E y)
    (hxy : x ≠ y) (hneg : x ≠ negInt y) : dotI x y = 0 := by
  obtain ⟨u, rfl, hu⟩ := M.exists_unit hn hx
  obtain ⟨v, rfl, hv⟩ := M.exists_unit hn hy
  have hne : u ≠ v := fun h => hxy (congrArg M.vec h)
  have hn' : u ≠ negInt v := fun h => hneg ((congrArg M.vec h).trans (M.neg v))
  rw [M.dot, U.unit_orth hu hv hne hn', Int.mul_zero]

end ScaledModel

/-- Select the positive first coordinate. -/
noncomputable def orient (x : IntVec n) : IntVec n :=
  if Normalized x then x else negInt x

theorem IsRow.orient_mem (hx : IsRow E x) : orient x ∈ rows E := by
  unfold orient
  split
  · exact mem_rows.mpr ⟨hx, by assumption⟩
  · exact mem_rows.mpr ⟨hx.neg, hx.2.1.normalized_or_neg.resolve_left (by assumption)⟩

theorem Normalized.orient_eq (hx : Normalized x) : orient x = x := if_pos hx

theorem Normalized.orient_neg_eq (hx : Normalized x) (hn : 0 < n) : orient (negInt x) = x := by
  have hn' : ¬ Normalized (negInt x) := fun h => h.ne_neg hx hn rfl
  rw [orient, if_neg hn']
  funext i
  simp [negInt]

theorem orient_orth (h : dotI x y = 0) : dotI (orient x) (orient y) = 0 := by
  unfold orient
  split <;> split <;> simp only [dotI_neg_left, dotI_neg_right, h, Int.neg_zero]

namespace ScaledModel

/-- The images of all unit lines, oriented as the normalized rows,
have the same underlying set as the counted rows. -/
theorem unit_rows (M : ScaledModel E.L U) (hE : E.IsCode)
    (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2 = 1) :
    let l := U.unitLinesList.map fun u => orient (M.vec u)
    l.Nodup ∧ (∀ x, x ∈ l ↔ x ∈ rows E) := by
  obtain ⟨hunit, horth, hfull⟩ := U.unitLinesList_spec
  have hrow (u) (hu : u ∈ U.unitLinesList) : IsRow E (M.vec u) :=
    (M.row_iff hE hn hm hodd u).mpr (hunit u hu)
  constructor
  · apply List.pairwise_map.mpr
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij he
    have h := horth ⟨i, hi⟩ ⟨j, hj⟩ (fun h => (Nat.ne_of_lt hij) (congrArg Fin.val h))
    simp only [List.get_eq_getElem] at h
    have h0 := orient_orth (show dotI (M.vec U.unitLinesList[i]) (M.vec U.unitLinesList[j]) = 0 by
      rw [M.dot, h, Int.mul_zero])
    have hs := (mem_rows.mp (hrow _ (List.getElem_mem hj)).orient_mem).1.2.1.dot_self
    rw [he, hs] at h0
    omega
  · intro x
    constructor
    · intro hx
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
      exact (hrow u hu).orient_mem
    · intro hx
      obtain ⟨hr, hnorm⟩ := mem_rows.mp hx
      obtain ⟨v, hv, hv1⟩ := M.exists_unit (by omega) hr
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

theorem count_units (M : ScaledModel E.L U) (hE : E.IsCode)
    (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2 = 1) :
    E.t + U.reducedRank = r := by
  obtain ⟨hnd, hmem⟩ := M.unit_rows hE hn hm hodd
  have hlen : E.t = U.unitLinesList.length := by
    unfold ModCode.t
    rw [← List.length_map (fun u => orient (M.vec u))]
    exact Nat.le_antisymm ((rows_nodup E).length_le_of_subset (fun _ hx => (hmem _).mpr hx))
      (hnd.length_le_of_subset (fun _ hx => (hmem _).mp hx))
  rw [hlen, U.unitLinesList_length_add_reducedRank]

theorem reducedRank {U : IntLattice n} (M : ScaledModel E.L U) (hE : E.IsCode)
    (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2 = 1) : U.reducedRank = E.r := by
  have := M.count_units hE hn hm hodd
  unfold ModCode.r
  omega

end ScaledModel

namespace ModCode.IsCode

theorem rows_orth (hE : E.IsCode) (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2 = 1)
    {x y : IntVec n} (hx : x ∈ rows E) (hy : y ∈ rows E) (hne : x ≠ y) : dotI x y = 0 := by
  obtain ⟨hx', hnx⟩ := mem_rows.mp hx
  obtain ⟨hy', hny⟩ := mem_rows.mp hy
  exact (hE.model hn hm hodd).orth (by omega) hx' hy' hne (hnx.ne_neg hny (by omega))

theorem t_le (hE : E.IsCode) (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2 = 1) : E.t ≤ n := by
  have := (hE.model hn hm hodd).count_units hE hn hm hodd
  omega

theorem t_add_r (hE : E.IsCode) (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2 = 1) :
    E.t + E.r = n := by
  have := hE.t_le hn hm hodd
  unfold ModCode.r
  omega

theorem lattice_reducedRank (hE : E.IsCode) (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2 = 1) :
    (hE.lattice hn hm hodd).reducedRank = E.r :=
  (hE.model hn hm hodd).reducedRank hE hn hm hodd

end ModCode.IsCode
end FJ.Combinatorics.PartialHadamards
