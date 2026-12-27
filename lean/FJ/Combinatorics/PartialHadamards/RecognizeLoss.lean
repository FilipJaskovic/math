import FJ.Combinatorics.PartialHadamards.RecognizeFrame
import FJ.Combinatorics.PartialHadamards.PathsDual
import FJ.Lattices.LongShadows.SplitProperties

/-!
# An index bound allowing losses of old rows

In the absence of norm-two vectors on the reduced part, equivalent new
rows have the same projection off the old rows. We choose one new row
per nonzero coset up to sign. Their number is bounded by the relative
index, and adjoining them to the old rows spans every new row.
-/

namespace FJ.Combinatorics.PartialHadamards

open FJ.Lattices.LongShadows

variable {m n : Nat} {E F : ModCode m n} {U : IntLattice n}

/-- Any list representing distinct classes of `F` modulo `E` has at most
the cardinality of a complete transversal. -/
theorem ModCode.length_le_index (hm : 0 < m) (l : List (IntVec n))
    (hf : ∀ x ∈ l, x ∈ F) (hp : l.Pairwise (fun x y => subInt x y ∉ E)) :
    l.length ≤ F.index E := by
  classical
  obtain ⟨r, hr, _, _, hcover⟩ := F.indexEq E hm
  let f (x : IntVec n) := if hx : x ∈ F then Classical.choose (hcover x hx) else zeroInt n
  have he (x) (hx : x ∈ l) : f x ∈ r ∧ subInt x (f x) ∈ E := by
    simp only [f, dif_pos (hf x hx)]
    exact Classical.choose_spec (hcover x (hf x hx))
  have hs : l.map f ⊆ r := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact (he x hx).1
  have hnd : (l.map f).Nodup := by
    apply List.pairwise_map.mpr
    apply hp.imp_of_mem
    intro x y hx hy hne h
    have := E.sub_mem (he x hx).2 (he y hy).2
    rw [h, show subInt (subInt x (f y)) (subInt y (f y)) = subInt x y by
      funext i; simp only [subInt]; omega] at this
    exact hne this
  simpa only [List.length_map, hr] using hnd.length_le_of_subset hs

namespace RowClasses

/-- Include zero and both orientations of every selected row. -/
def signed : List (IntVec n) → List (IntVec n)
  | [] => [zeroInt n]
  | x :: xs => x :: negInt x :: signed xs

theorem signed_length (xs : List (IntVec n)) : (signed xs).length = 2 * xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [signed, List.length_cons, List.length_cons, List.length_cons, ih]; omega

theorem mem_signed {xs : List (IntVec n)} {x : IntVec n} :
    x ∈ signed xs ↔ x = zeroInt n ∨ ∃ y ∈ xs, x = y ∨ x = negInt y := by
  induction xs with
  | nil => simp [signed]
  | cons y ys ih =>
    rw [signed, List.mem_cons, List.mem_cons, ih]
    simp only [List.mem_cons]
    grind

theorem neg_mem_signed {xs : List (IntVec n)} {x : IntVec n} (hx : x ∈ signed xs) :
    negInt x ∈ signed xs := by
  rw [mem_signed] at hx ⊢
  rcases hx with rfl | ⟨y, hy, rfl | rfl⟩
  · exact Or.inl (funext fun _ => rfl)
  · exact Or.inr ⟨x, hy, Or.inr rfl⟩
  · exact Or.inr ⟨y, hy, Or.inl (funext fun _ => Int.neg_neg _)⟩

/-- Select representatives only for classes occupied by the input list. -/
theorem select (E : ModCode m n) (hodd : m%2 = 1) (xs : List (IntVec n)) :
    ∃ ys : List (IntVec n), ys ⊆ xs ∧
      (signed ys).Pairwise (fun x y => subInt x y ∉ E) ∧
      ∀ x ∈ xs, ∃ y ∈ signed ys, subInt x y ∈ E := by
  induction xs with
  | nil => exact ⟨[], by simp, by simp [signed], by simp⟩
  | cons x xs ih =>
    obtain ⟨ys, hs, hp, hc⟩ := ih
    by_cases h : ∃ y ∈ signed ys, subInt x y ∈ E
    · refine ⟨ys, fun _ hy => List.mem_cons_of_mem _ (hs hy), hp, ?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact h
      · exact hc z hz
    · refine ⟨x :: ys, List.cons_subset_cons _ hs, ?_, ?_⟩
      · rw [signed, List.pairwise_cons, List.pairwise_cons]
        refine ⟨?_, ?_, hp⟩
        · intro y hy he
          rcases List.mem_cons.mp hy with rfl | hy
          · have h2 : smulInt 2 x ∈ E := by
              rw [show smulInt 2 x = subInt x (negInt x) by
                funext i; simp only [subInt, smulInt, negInt]; omega]
              exact he
            apply h
            refine ⟨zeroInt n, mem_signed.mpr (Or.inl rfl), ?_⟩
            rw [show subInt x (zeroInt n) = x by funext i; simp [subInt, zeroInt]]
            exact E.cancel_two hodd h2
          · exact h ⟨y, hy, he⟩
        · intro y hy he
          apply h
          refine ⟨negInt y, neg_mem_signed hy, ?_⟩
          rw [show subInt x (negInt y) = negInt (subInt (negInt x) y) by
            funext i; simp only [subInt, negInt]; omega]
          exact E.neg_mem he
      · intro z hz
        rw [signed]
        rcases List.mem_cons.mp hz with rfl | hz
        · refine ⟨z, List.mem_cons_self, ?_⟩
          rw [show subInt z z = zeroInt n by funext i; simp [subInt, zeroInt]]
          exact E.zero_mem
        · obtain ⟨y, hy, he⟩ := hc z hz
          exact ⟨y, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy), he⟩

/-- The rank comparison only needs integral linear dependence. If fewer
tests than rows sufficed, a nonzero combination of the rows would be
perpendicular to every test and therefore to each of those same rows. -/
theorem length_le_of_span (hF : F.IsCode) (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2 = 1)
    (test : List (IntVec n))
    (hspan : ∀ z, (∀ u ∈ test, dotI z u = 0) → ∀ x ∈ rows F, dotI z x = 0) :
    F.t ≤ test.length := by
  apply Classical.byContradiction
  intro hlt
  have hlen : test.length + 1 ≤ (rows F).length := Nat.lt_of_not_ge hlt
  let r (i : Fin (test.length+1)) := (rows F).get (Fin.castLE hlen i)
  have hr (i) : r i ∈ rows F := List.get_mem _ _
  have hinj : Function.Injective r := by
    intro i j h
    have hnd := List.pairwise_iff_getElem.mp (rows_nodup F)
    have h₁ : ¬ i.val < j.val := fun hij => hnd _ _ (by omega) (by omega) hij h
    have h₂ : ¬ j.val < i.val := fun hji => hnd _ _ (by omega) (by omega) hji h.symm
    exact Fin.ext (by omega)
  let v (i) : IntVec test.length := fun j => dotI (r i) (test.get j)
  obtain ⟨c, hc, hdep⟩ := int_dependence v
  let z := linCombInt c r
  have hzt : ∀ u ∈ test, dotI z u = 0 := by
    intro u hu
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hu
    rw [dotI_linComb_left]
    exact congrFun hdep j
  apply hc
  funext i
  have hzi := hspan z hzt (r i) (hr i)
  rw [dotI_linComb_left, sumFinInt_congr
    (g := fun j => if j = i then c j * (n : Int) else 0)
    (fun j => by
      by_cases h : j = i
      · subst j
        rw [(mem_rows.mp (hr i)).1.2.1.dot_self, if_pos rfl]
      · rw [hF.rows_orth hn hm hodd (hr j) (hr i) (fun e => h (hinj e)),
          Int.mul_zero, if_neg h]), sumFinInt_single] at hzi
  exact (Int.mul_eq_zero.mp hzi).resolve_right (by omega)

theorem signed_in_code {ys : List (IntVec n)} (hs : ys ⊆ rows F) :
    ∀ x ∈ signed ys, x ∈ F := by
  intro x hx
  rcases mem_signed.mp hx with rfl | ⟨y, hy, hx⟩
  · exact F.zero_mem
  · have h := (mem_rows.mp (hs hy)).1.1
    rcases hx with rfl | rfl
    · exact h
    · exact F.neg_mem h

private theorem orth_row {x z : IntVec n} (hz : ∀ u ∈ rows E, dotI z u = 0)
    (hx : IsRow E x) : dotI z x = 0 := by
  rcases hx.mem_rows_or_neg with hx | hx
  · exact hz _ hx
  · have := hz _ hx
    rw [dotI_neg_right] at this
    omega

/-- A norm-two vector outside the reduced lattice is a sum of two units. -/
theorem norm_two_split (hroot : ∀ z, U.reducedLattice.normI z ≠ 2)
    {v : IntVec n} (hv : U.normI v = 2) :
    ∃ a b, U.IsUnit a ∧ U.IsUnit b ∧ v = addInt a b := by
  have hn : ¬ U.redSubgroup v := by
    intro hr
    obtain ⟨z, rfl⟩ := (U.reducedInclusion_range v).mp hr
    exact hroot z ((U.reducedInclusion_dot.norm z).symm.trans hv)
  have he : ∃ a, U.IsUnit a ∧ U.dotI a v ≠ 0 := by
    apply Classical.byContradiction
    intro h
    exact hn fun a ha => Classical.byContradiction fun hne => h ⟨a, ha, hne⟩
  obtain ⟨a, ha, hne⟩ := he
  have hpos : ∃ u, U.IsUnit u ∧ 0 < U.dotI v u := by
    rcases Int.lt_or_gt_of_ne hne with h | h
    · exact ⟨negInt a, (U.normI_neg _).trans ha, by rw [U.dotI_neg_right, U.dotI_comm]; omega⟩
    · exact ⟨a, ha, by rw [U.dotI_comm]; exact h⟩
  obtain ⟨u, hu, hp⟩ := hpos
  refine ⟨u, subInt v u, hu, ?_, ?_⟩
  · have hnn := U.normI_nonneg (subInt v u)
    unfold IntLattice.IsUnit at hu ⊢
    rw [U.normI_sub] at hnn ⊢
    omega
  · funext i; simp only [addInt, subInt]; omega

/-- A vector perpendicular to the old rows is perpendicular to every
root of the old lattice. -/
private theorem orth_root (M : ScaledModel E.L U) (hE : E.IsCode)
    (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2 = 1)
    (hroot : ∀ z, U.reducedLattice.normI z ≠ 2) {z d : IntVec n}
    (hz : ∀ u ∈ rows E, dotI z u = 0) (hd : E.L d) (hnorm : dotI d d = 2*n) :
    dotI z d = 0 := by
  obtain ⟨v, rfl⟩ := M.onto hd
  rw [M.norm, Int.mul_comm 2] at hnorm
  have hv := Int.eq_of_mul_eq_mul_left (show (n : Int) ≠ 0 by omega) hnorm
  obtain ⟨a, b, ha, hb, rfl⟩ := norm_two_split hroot hv
  rw [M.add, dotI_add_right, orth_row hz ((M.row_iff hE hn hm hodd a).mpr ha),
    orth_row hz ((M.row_iff hE hn hm hodd b).mpr hb), Int.add_zero]

/-- Equality in the quotient forces identical pairings against the
perpendicular complement of the old rows. -/
theorem equal_projection (M : ScaledModel E.L U) (hE : E.IsCode)
    (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2 = 1)
    (hroot : ∀ z, U.reducedLattice.normI z ≠ 2) (hF : F.IsCode)
    {z x y : IntVec n} (hz : ∀ u ∈ rows E, dotI z u = 0)
    (hx : IsRow F x) (hy : IsRow F y) (he : subInt x y ∈ E) :
    dotI z x = dotI z y := by
  by_cases h : x = y
  · rw [h]
  by_cases hneg : x = negInt y
  · have hyE : y ∈ E := by
      apply E.cancel_two hodd
      rw [show smulInt 2 y = negInt (subInt x y) by
        rw [hneg]; funext i; simp only [smulInt, subInt, negInt]; omega]
      exact E.neg_mem he
    have hz' := orth_row hz (show IsRow E y from ⟨hyE, hy.2⟩)
    rw [hneg, dotI_neg_right, hz']
    rfl
  have ho := (hF.model hn hm hodd).orth (by omega) hx hy h hneg
  have hd : E.L (subInt x y) := ⟨he, (F.L_subgroup.sub_mem hx.mem_L hy.mem_L).2⟩
  have hn' : dotI (subInt x y) (subInt x y) = 2*n := by
    rw [dotI_sub_left, dotI_sub_right, dotI_sub_right, dotI_comm y x, ho,
      hx.2.1.dot_self, hy.2.1.dot_self]
    omega
  have hzero := orth_root M hE hn hm hodd hroot hz hd hn'
  rw [dotI_sub_right] at hzero
  omega

end RowClasses

open RowClasses

namespace ScaledModel

/-- Representatives of distinct nonzero pairs in the quotient, chosen
among the new rows. They account for the full gain even with losses. -/
theorem loss_reps (M : ScaledModel E.L U) (hE : E.IsCode)
    (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2 = 1)
    (hroot : ∀ z, U.reducedLattice.normI z ≠ 2) (hF : F.IsCode) :
    ∃ ys : List (IntVec n), ys ⊆ rows F ∧
      (signed ys).Pairwise (fun x y => subInt x y ∉ E) ∧ F.t ≤ E.t + ys.length := by
  obtain ⟨ys, hs, hp, hc⟩ := RowClasses.select E hodd (rows F)
  refine ⟨ys, hs, hp, ?_⟩
  change F.t ≤ (rows E).length + ys.length
  rw [← List.length_append]
  apply length_le_of_span hF hn hm hodd
  intro z hz x hx
  have hzE : ∀ u ∈ rows E, dotI z u = 0 := fun u hu => hz u (List.mem_append.mpr (Or.inl hu))
  have hzY : ∀ u ∈ ys, dotI z u = 0 := fun u hu => hz u (List.mem_append.mpr (Or.inr hu))
  have hxF := (mem_rows.mp hx).1
  obtain ⟨y, hy, he⟩ := hc x hx
  rcases mem_signed.mp hy with rfl | ⟨u, hu, hy⟩
  · rw [show subInt x (zeroInt n) = x by funext i; simp [subInt, zeroInt]] at he
    exact orth_row hzE ⟨he, hxF.2⟩
  · have huF := (mem_rows.mp (hs hu)).1
    rcases hy with rfl | rfl
    · exact (equal_projection M hE hn hm hodd hroot hF hzE hxF huF he).trans (hzY y hu)
    · rw [equal_projection M hE hn hm hodd hroot hF hzE hxF huF.neg he,
        dotI_neg_right, hzY u hu]
      rfl

/-- Lemma 3.5 in additive form, valid even when the number of rows falls. -/
theorem loss_bound (M : ScaledModel E.L U) (hE : E.IsCode)
    (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2 = 1)
    (hroot : ∀ z, U.reducedLattice.normI z ≠ 2) (hF : F.IsCode) :
    2 * F.t + 1 ≤ 2 * E.t + E.index F := by
  obtain ⟨ys, hs, hp, ht⟩ := M.loss_reps hE hn hm hodd hroot hF
  have hl := ModCode.length_le_index (by omega) _ (signed_in_code hs) hp
  rw [signed_length, ModCode.index_symm (by omega) hF.selfDual hE.selfDual] at hl
  omega

end ScaledModel

theorem ModCode.IsCode.loss_bound (hE : E.IsCode) (hn : n = 4*m)
    (hm : 3 ≤ m) (hodd : m%2 = 1)
    (hroot : ∀ z, (hE.lattice hn hm hodd).reducedLattice.normI z ≠ 2) (hF : F.IsCode) :
    2 * F.t + 1 ≤ 2 * E.t + E.index F :=
  (hE.model hn hm hodd).loss_bound hE hn hm hodd hroot hF

namespace CharacteristicFrame

theorem loss_reps (M : CharacteristicFrame U) (hn : n = 4*m)
    (hm : 3 ≤ m) (hodd : m%2 = 1) (hroot : ∀ z, U.reducedLattice.normI z ≠ 2) (hF : F.IsCode) :
    ∃ ys : List (IntVec n), ys ⊆ rows F ∧
      (signed ys).Pairwise (fun x y => subInt x y ∉ M.code m) ∧
      F.t ≤ (M.code m).t + ys.length :=
  (M.model hn hm hodd).loss_reps (M.isCode hn hm hodd) hn hm hodd hroot hF

theorem loss_bound (M : CharacteristicFrame U) (hn : n = 4*m)
    (hm : 3 ≤ m) (hodd : m%2 = 1) (hroot : ∀ z, U.reducedLattice.normI z ≠ 2) (hF : F.IsCode) :
    2 * F.t + 1 ≤ 2 * (M.code m).t + (M.code m).index F :=
  (M.model hn hm hodd).loss_bound (M.isCode hn hm hodd) hn hm hodd hroot hF

end CharacteristicFrame
end FJ.Combinatorics.PartialHadamards
