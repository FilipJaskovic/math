import FJ.Lattices.LongShadows.CircuitsBasic

/-!
# Binary relations among the order-two labels

We use the usual binary pairing on words. A subword describes a subset of
a support. Minimal nonempty relations are the circuits of the label set.
-/
namespace FJ.Lattices.LongShadows.Circuits

open FJ.BinaryShadows

variable {m : Nat} {H : IntVec m → Prop} {x y z p : Word m} {i : Fin m}

noncomputable def support (x : Word m) := indices fun j => x j = true

theorem mem_support : i ∈ support x ↔ x i = true := mem_indices

def Below (x y : Word m) : Prop := ∀ j, x j = true → y j = true

theorem Below.refl (x : Word m) : Below x x := fun _ h => h

theorem Below.trans (hxy : Below x y) (hyz : Below y z) : Below x z :=
  fun i hi => hyz i (hxy i hi)

theorem Below.antisymm (hxy : Below x y) (hyx : Below y x) : x = y := by
  funext i; exact Bool.eq_iff_iff.mpr ⟨hxy i, hyx i⟩

theorem Below.add (hx : Below x p) (hy : Below y p) : Below (x ⊞ y) p := by
  intro i hi
  by_cases h : x i = true
  · exact hx i h
  · exact hy i (by simpa [Bool.eq_false_iff.mpr h] using hi)

theorem Below.false_of_false (h : Below x y) (hi : y i = false) : x i = false :=
  Bool.eq_false_iff.mpr fun hx => Bool.false_ne_true (hi.symm.trans (h i hx))

theorem below_unit_iff : Below (unit i) x ↔ x i = true := by
  simp [Below, unit]

theorem Below.weight_le (h : Below x y) : weight x ≤ weight y := size_mono h

theorem Below.weight_add (h : Below x y) : weight x + weight (x ⊞ y) = weight y := by
  have he := weight_add_linear x y
  have hs : size (fun i => x i = true ∧ y i = true) = weight x :=
    size_eq fun i => ⟨And.left, fun hi => ⟨hi, h i hi⟩⟩
  rw [hs] at he
  omega

theorem add_zero_iff : x ⊞ y = zero m ↔ x = y := by
  rw [← plus_cancel_left x x y, plus_self, eq_comm]

theorem Below.eq_of_weight (h : Below x y) (hw : weight x = weight y) : x = y := by
  have he := h.weight_add
  exact add_zero_iff.mp (weight_eq_zero_iff.mp (by omega))

theorem Below.dot_iff (h : Below x y) : dot x y = false ↔ weight x % 2 = 0 := by
  have hs : size (fun i => x i = true ∧ y i = true) = weight x :=
    size_eq fun i => ⟨And.left, fun hi => ⟨hi, h i hi⟩⟩
  simp only [dot, hs, decide_eq_false_iff_not]
  omega

theorem weight_insert (hi : x i = false) : weight (unit i ⊞ x) = weight x + 1 := by
  have he := weight_add_linear (unit i) x
  rw [weight_unit, size_empty (by
    intro j
    simp only [unit, decide_eq_true_eq]
    rintro ⟨rfl, hj⟩
    exact Bool.false_ne_true (hi.symm.trans hj))] at he
  omega

theorem below_insert (hi : x i = false) : Below x (unit i ⊞ x) := by
  intro j hj
  have hn : i ≠ j := by rintro rfl; exact Bool.false_ne_true (hi.symm.trans hj)
  simp [unit, hn, hj]

theorem below_erase (h : Below y (unit i ⊞ x)) (hi : y i = false) : Below y x := by
  intro j hj
  have hn : i ≠ j := by rintro rfl; exact Bool.false_ne_true (hi.symm.trans hj)
  simpa [unit, hn] using h j hj

theorem below_insert_both (h : Below y x) (hi : x i = false) :
    Below (unit i ⊞ y) (unit i ⊞ x) := by
  exact Below.add (below_unit_iff.mpr (by simp [unit, hi])) (h.trans (below_insert hi))

theorem exists_unit_of_one (hw : weight x = 1) : ∃ i, x = unit i := by
  obtain ⟨j, hj⟩ := exists_true_of_ne_zero (weight_pos_iff.mp (by omega : 0 < weight x))
  exact ⟨j, ((below_unit_iff.mpr hj).eq_of_weight ((weight_unit j).trans hw.symm)).symm⟩

/-- All positions in the support have binary labels. -/
def Binary (H : IntVec m → Prop) (x : Word m) : Prop :=
  ∀ i, x i = true → Two H i

theorem Binary.of_below (h : Binary H y) (hp : Below x y) : Binary H x :=
  fun j hj => h j (hp j hj)

theorem Binary.add (hx : Binary H x) (hy : Binary H y) : Binary H (x ⊞ y) := by
  intro j hj
  by_cases h : x j = true
  · exact hx j h
  · exact hy j (by simpa [Bool.eq_false_iff.mpr h] using hj)

theorem binary_unit : Binary H (unit i) ↔ Two H i := by simp [Binary, unit]

/-- Relations supported on the binary labels, viewed as a binary code. -/
def Rel (H : IntVec m → Prop) : Code m := fun x => Binary H x ∧ H (bits x)

theorem linear_rel (hH : IsIntSubgroup H) : Linear (Rel H) where
  zero_mem := ⟨by simp [Binary, zero], hH.zero_mem⟩
  add_mem {x y} hx hy := by
    refine ⟨hx.1.add hy.1, ?_⟩
    have hb : ∀ i, addInt (bits x) (bits y) i ≠ 0 → Two H i := by
      intro i hi
      by_cases h : x i = true
      · exact hx.1 i h
      · exact hy.1 i (by
          cases h' : y i
          · simp [addInt, bits, h, h'] at hi
          · rfl)
    have he : residues (addInt (bits x) (bits y)) = x ⊞ y := by
      funext i
      cases hx' : x i <;> cases hy' : y i <;> simp [residues, bits, addInt, hx', hy']
    have hr := (mem_iff_residues hH _ hb).mp (hH.add_mem hx.2 hy.2)
    rwa [he] at hr

/-- The order-two labels of the original list are nonzero and distinct. -/
structure Simple (H : IntVec m → Prop) : Prop where
  subgroup : IsIntSubgroup H
  no_zero : ∀ i, ¬ H (unitInt i)
  distinct : ∀ i j, Two H i → H (subInt (unitInt j) (unitInt i)) → j = i

theorem Simple.no_unit (s : Simple H) (i : Fin m) : ¬ Rel H (unit i) := by
  intro h; exact s.no_zero i (bits_unit i ▸ h.2)

theorem Simple.eq_of_pair (s : Simple H) (h : Rel H (unit i ⊞ unit j)) : i = j := by
  apply Classical.byContradiction
  intro hne
  have hi := h.1 i (by simp [unit, Ne.symm hne])
  have he : subInt (unitInt j) (unitInt i) =
      subInt (bits (unit i ⊞ unit j)) (smulInt 2 (unitInt i)) := by
    funext a
    by_cases hia : a = i
    · subst a; simp [unit, bits, unitInt, smulInt, subInt, hne, Ne.symm hne]
    · simp [unit, bits, unitInt, smulInt, subInt, hia, Ne.symm hia, eq_comm]
  apply hne
  exact (s.distinct i j hi (by rw [he]; exact s.subgroup.sub_mem h.2 hi)).symm

theorem Simple.min_weight (s : Simple H) (h : Rel H x) (hne : x ≠ zero m) :
    3 ≤ weight x := by
  have hp := weight_pos_iff.mpr hne
  apply Classical.byContradiction
  intro hsmall
  rcases (by omega : weight x = 1 ∨ weight x = 2) with hw | hw
  · obtain ⟨j, rfl⟩ := exists_unit_of_one hw
    exact s.no_unit j h
  · obtain ⟨i, hi⟩ := exists_true_of_ne_zero hne
    have he := (below_unit_iff.mpr hi).weight_add
    rw [weight_unit] at he
    obtain ⟨j, hj⟩ := exists_unit_of_one (by omega : weight (unit i ⊞ x) = 1)
    have hpair : x = unit i ⊞ unit j := by rw [← hj, ← plus_assoc, plus_self, zero_plus]
    rw [hpair] at h
    rw [hpair, s.eq_of_pair h, plus_self] at hne
    exact hne rfl

/-- A nonempty relation with no nonempty proper subrelation. -/
structure Circuit (H : IntVec m → Prop) (x : Word m) : Prop where
  rel : Rel H x
  ne : x ≠ zero m
  minimal : ∀ y, Rel H y → Below y x → y = zero m ∨ y = x

theorem Simple.small_circuit (s : Simple H) (hx : Rel H x)
    (hne : x ≠ zero m) (hw : weight x < 6) : Circuit H x := by
  refine ⟨hx, hne, ?_⟩
  intro y hy hb
  by_cases he : y = zero m
  · exact .inl he
  right
  apply Classical.byContradiction
  intro hnx
  have h1 := s.min_weight hy he
  have h2 := s.min_weight ((linear_rel s.subgroup).add_mem hy hx)
    (fun h => hnx (add_zero_iff.mp h))
  have := hb.weight_add
  omega

/-- A mask orthogonal to all binary relations on `p`. -/
def Ann (H : IntVec m → Prop) (p c : Word m) : Prop :=
  ∀ x, Rel H x → Below x p → dot c x = false

theorem functional_iff (hp : Binary H p) :
    Functional H (support p) x ↔ Below x p ∧ Ann H p x := by
  have he : ∀ u, On (support p) u ↔ Below u p := by
    intro u; simp only [On, Below, mem_support]
  rw [Functional, he]
  constructor
  · exact fun h => ⟨h.1, fun u hu hb => h.2 u ((he u).mpr hb) hu.2⟩
  · exact fun h => ⟨h.1, fun u hb hu =>
      h.2 u ⟨hp.of_below ((he u).mp hb), hu⟩ ((he u).mp hb)⟩

/-- Word formulation of the two selector bounds. -/
theorem Selector.words (s : Selector H) {c : Word m}
    (hp : Binary H p) (hc : Below c p) (ha : Ann H p c) (ws : List Nat)
    (hw : ∀ x, Below x c → Ann H p x → weight x = 0 ∨ weight x ∈ ws) :
    weight c ≤ 2 * ws.length ∧ (Closed H (support p) → 2 * weight c ≤ weight p + ws.length) :=
  s (support p) c ws (nodup_indices _) (fun _ hi => hp _ (mem_support.mp hi))
    ((functional_iff hp).mpr ⟨hc, ha⟩)
    (fun x hx hb => hw x hb ((functional_iff hp).mp hx).2)

end FJ.Lattices.LongShadows.Circuits
