import FJ.Lattices.LongShadows.CyclesPath

/-!
# Subgroup chains and sign characters

A path gives a normal form by choosing one of the two cosets at each
step. The freedom of the sign on each balanced pivot removes all such
pivots from the expression for a double. This avoids counting characters
or assuming a direct sum decomposition of the label group.
-/

namespace FJ.Lattices.LongShadows

open Classical

variable {m k : Nat} {H J K : IntVec m → Prop} {I B I' B' : List (Fin m)}
  {i : Fin m} {x : IntVec m} {χ δ : IntVec m → Bool}

theorem LabelPath.append (p : LabelPath H J I B) (q : LabelPath J K I' B') :
    LabelPath H K (I' ++ I) (B' ++ B) := by
  induction q with
  | start => exact p
  | single _ h h2 h1 ih => exact ih.single h h2 h1
  | balanced _ h h2 h1 ih => exact ih.balanced h h2 h1

theorem LabelPath.pivot (p : LabelPath H J I B) (hH : IsIntSubgroup H)
    (hi : i ∈ I ∨ i ∈ B) : J (unitInt i) := by
  induction p with
  | start => simp at hi
  | @single J I B j p _ _ _ ih =>
    by_cases h : i = j
    · subst i; exact labelJoin_pivot (p.subgroup hH) j
    · left; apply ih; simpa [h] using hi
  | @balanced J I B j p _ _ _ ih =>
    by_cases h : i = j
    · subst i; exact labelJoin_pivot (p.subgroup hH) j
    · left; apply ih; simpa [h] using hi

theorem LabelPath.nodup (p : LabelPath H J I B) (hH : IsIntSubgroup H) :
    I.Nodup ∧ B.Nodup := by
  induction p with
  | start => simp
  | single p h _ _ ih =>
    exact ⟨List.nodup_cons.mpr ⟨fun hi => h (p.pivot hH (.inl hi)), ih.1⟩, ih.2⟩
  | balanced p h _ _ ih =>
    exact ⟨ih.1, List.nodup_cons.mpr ⟨fun hi => h (p.pivot hH (.inr hi)), ih.2⟩⟩

theorem LabelPath.full (p : LabelPath H J I B) (hH : IsIntSubgroup H)
    (hf : ∀ i, J (unitInt i)) (x : IntVec m) : J x := by
  have he : x = linCombInt x unitInt := by
    funext j
    rw [linCombInt, ← sumFinInt_single j x]
    apply sumFinInt_congr
    intro i
    by_cases hij : i = j
    · subst i; simp [unitInt]
    · simp [unitInt, hij, Ne.symm hij]
  rw [he]
  exact (p.subgroup hH).linComb_mem _ _ hf

private noncomputable def remaining (J : IntVec m → Prop) : List (Fin m) :=
  (List.finRange m).filter fun i => decide (¬ J (unitInt i))

private theorem mem_remaining : i ∈ remaining J ↔ ¬J (unitInt i) := by
  simp [remaining, List.mem_finRange]

private theorem remaining_lt (hJ : IsIntSubgroup J) (hi : ¬J (unitInt i)) :
    (remaining (labelJoin J i)).length < (remaining J).length := by
  have hn : (i :: remaining (labelJoin J i)).Nodup := by
    refine List.nodup_cons.mpr ⟨fun h => mem_remaining.mp h (labelJoin_pivot hJ i), ?_⟩
    exact (List.nodup_finRange m).filter _
  have hs : i :: remaining (labelJoin J i) ⊆ remaining J := by
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact mem_remaining.mpr hi
    · exact mem_remaining.mpr fun h => mem_remaining.mp hj (.inl h)
  exact hn.length_le_of_subset hs

/-- Complete a given path. The continuation can be reused after a different
initial segment ending at the same subgroup. -/
theorem LabelPaths.complete (paths : LabelPaths H k) {J I B} (p : LabelPath H J I B) :
    ∃ K I' B', LabelPath J K I' B' ∧ ∀ i, K (unitInt i) := by
  by_cases hf : ∀ i, J (unitInt i)
  · exact ⟨J, [], [], .start, hf⟩
  obtain ⟨i, hi, h2⟩ := paths.next p hf
  have hlt := remaining_lt (p.subgroup paths.subgroup) hi
  by_cases h : labelSingle J i
  · obtain ⟨K, I', B', q, e⟩ := paths.complete (p.single hi h2 h)
    exact ⟨K, _, _, (LabelPath.single .start hi h2 h).append q, e⟩
  · obtain ⟨K, I', B', q, e⟩ := paths.complete (p.balanced hi h2 h)
    exact ⟨K, _, _, (LabelPath.balanced .start hi h2 h).append q, e⟩
termination_by (remaining J).length

namespace LabelSign

theorem double (h : LabelSign H χ) (x : IntVec m) : χ (smulInt 2 x) = false := by
  have he : smulInt 2 x = addInt x x := by funext i; simp only [smulInt, addInt]; omega
  rw [he, h.add, Bool.xor_self]

theorem congr (h : LabelSign H χ) {x y : IntVec m} (he : H (subInt x y)) : χ x = χ y := by
  have ex : x = addInt (subInt x y) y := by funext i; simp only [addInt, subInt]; omega
  rw [ex, h.add, h.vanish _ he, Bool.false_xor]

theorem xor (h : LabelSign H χ) (g : LabelSign H δ) :
    LabelSign H (fun x => χ x ^^ δ x) where
  vanish := by intro x hx; rw [h.vanish x hx, g.vanish x hx, Bool.xor_self]
  add := by
    intro x y
    rw [h.add, g.add]
    cases χ x <;> cases χ y <;> cases δ x <;> cases δ y <;> rfl

end LabelSign

/-- Character values on the pivots determine the restriction to the subgroup. -/
theorem LabelPath.agree (p : LabelPath H J I B) (h : LabelSign H χ) (g : LabelSign H δ)
    (hI : ∀ i ∈ I, χ (unitInt i) = δ (unitInt i))
    (hB : ∀ i ∈ B, χ (unitInt i) = δ (unitInt i)) (hx : J x) : χ x = δ x := by
  induction p generalizing x with
  | start => rw [h.vanish _ hx, g.vanish _ hx]
  | @single J I B i _ _ _ _ ih =>
    have prev : ∀ {y}, J y → χ y = δ y := fun {_} hy =>
      ih (fun j hj => hI j (List.mem_cons_of_mem _ hj)) hB hy
    rcases hx with hx | hx
    · exact prev hx
    · have he : x = addInt (subInt x (unitInt i)) (unitInt i) := by
        funext j; simp only [addInt, subInt]; omega
      rw [he, h.add, g.add, prev hx, hI i (by simp)]
  | @balanced J I B i _ _ _ _ ih =>
    have prev : ∀ {y}, J y → χ y = δ y := fun {_} hy =>
      ih hI (fun j hj => hB j (List.mem_cons_of_mem _ hj)) hy
    rcases hx with hx | hx
    · exact prev hx
    · have he : x = addInt (subInt x (unitInt i)) (unitInt i) := by
        funext j; simp only [addInt, subInt]; omega
      rw [he, h.add, g.add, prev hx, hB i (by simp)]

/-- Divide two terminal signs to assign arbitrary balanced signs while fixing
all singleton labels. -/
theorem LabelPaths.shifts (paths : LabelPaths H k) (p : LabelPath H J I B)
    (hf : ∀ i, J (unitInt i)) (f : Fin m → Bool) :
    ∃ χ : IntVec m → Bool, LabelSign H χ ∧ (∀ i ∈ I, χ (unitInt i) = false) ∧
      (∀ i ∈ B, χ (unitInt i) = f i) := by
  obtain ⟨χ, hχ, hi, hb⟩ := paths.signs p hf f
  obtain ⟨δ, hδ, gi, gb⟩ := paths.signs p hf (fun _ => false)
  refine ⟨_, hχ.xor hδ, ?_, ?_⟩
  · intro j hj; rw [hi j hj, gi j hj, Bool.xor_self]
  · intro j hj; rw [hb j hj, gb j hj, Bool.xor_false]

/-- Add the labels of a subset of positions. -/
def labelSum : List (Fin m) → IntVec m
  | [] => zeroInt m
  | i :: l => addInt (unitInt i) (labelSum l)

theorem LabelPath.expression (p : LabelPath H J I B) (hx : J x) :
    ∃ S T, S.Sublist I ∧ T.Sublist B ∧ H (subInt x (addInt (labelSum S) (labelSum T))) := by
  induction p generalizing x with
  | start =>
    refine ⟨[], [], .refl _, .refl _, ?_⟩
    have e : subInt x (addInt (zeroInt m) (zeroInt m)) = x := by
      funext i; simp [addInt, subInt, zeroInt]
    simpa only [labelSum, e] using hx
  | @single J I B i _ _ _ _ ih =>
    rcases hx with hx | hx
    · obtain ⟨S, T, hs, ht, he⟩ := ih hx
      exact ⟨S, T, hs.cons i, ht, he⟩
    · obtain ⟨S, T, hs, ht, he⟩ := ih hx
      refine ⟨i::S, T, hs.cons_cons i, ht, ?_⟩
      have eq : subInt x (addInt (labelSum (i::S)) (labelSum T)) =
          subInt (subInt x (unitInt i)) (addInt (labelSum S) (labelSum T)) := by
        funext j; simp only [labelSum, subInt, addInt]; omega
      rw [eq]; exact he
  | @balanced J I B i _ _ _ _ ih =>
    rcases hx with hx | hx
    · obtain ⟨S, T, hs, ht, he⟩ := ih hx
      exact ⟨S, T, hs, ht.cons i, he⟩
    · obtain ⟨S, T, hs, ht, he⟩ := ih hx
      refine ⟨S, i::T, hs, ht.cons_cons i, ?_⟩
      have eq : subInt x (addInt (labelSum S) (labelSum (i::T))) =
          subInt (subInt x (unitInt i)) (addInt (labelSum S) (labelSum T)) := by
        funext j; simp only [labelSum, subInt, addInt]; omega
      rw [eq]; exact he

theorem LabelSign.zero (h : LabelSign H χ) : χ (zeroInt m) = false := by
  have he : addInt (zeroInt m) (zeroInt m) = zeroInt m := by funext i; simp [addInt, zeroInt]
  simpa only [he, Bool.xor_self] using h.add (zeroInt m) (zeroInt m)

theorem LabelSign.sum_zero (h : LabelSign H χ)
    (hi : ∀ i ∈ I, χ (unitInt i) = false) : χ (labelSum I) = false := by
  induction I with
  | nil => exact h.zero
  | cons i I ih =>
    rw [labelSum, h.add, hi i (by simp), Bool.false_xor]
    exact ih fun j hj => hi j (List.mem_cons_of_mem _ hj)

theorem LabelSign.sum_one (h : LabelSign H χ) (hn : I.Nodup) (hi : i ∈ I)
    (ht : ∀ j ∈ I, χ (unitInt j) = decide (j = i)) : χ (labelSum I) = true := by
  induction I with
  | nil => simp at hi
  | cons j I ih =>
    have ⟨hj, hI⟩ := List.nodup_cons.mp hn
    rw [labelSum, h.add, ht j (by simp)]
    by_cases hji : j = i
    · subst j
      have hz := h.sum_zero (I := I) fun a ha => by
        rw [ht a (List.mem_cons_of_mem _ ha)]
        exact decide_eq_false_iff_not.mpr (by rintro rfl; contradiction)
      simp [hz]
    · have hmem : i ∈ I := (List.mem_cons.mp hi).resolve_left (Ne.symm hji)
      have hh := ih hI hmem fun a ha => ht a (List.mem_cons_of_mem _ ha)
      simp [hji, hh]

/-- A sign character can negate this singleton pivot alone among all
singleton pivots. Such a pivot cannot appear in a double. -/
def LabelCanFlip (H : IntVec m → Prop) (I : List (Fin m)) (i : Fin m) : Prop :=
  ∃ χ : IntVec m → Bool, LabelSign H χ ∧ ∀ j ∈ I, χ (unitInt j) = decide (j = i)

/-- Express a double in the order of the singleton pivots, with the most
recent pivot first. An all-negative sign forces this expression to be even. -/
theorem LabelPaths.double_expression (paths : LabelPaths H k) (p : LabelPath H J I B)
    (hf : ∀ i, J (unitInt i)) (x : IntVec m) :
    ∃ D, D.Sublist I ∧ (∀ i ∈ D, ¬ LabelCanFlip H I i) ∧
      H (subInt (smulInt 2 x) (labelSum D)) := by
  obtain ⟨D, T, hd, ht, he⟩ := p.expression (p.full paths.subgroup hf (smulInt 2 x))
  have ⟨hnI, hnB⟩ := p.nodup paths.subgroup
  have ht0 : T = [] := by
    cases T with
    | nil => rfl
    | cons i T =>
      obtain ⟨χ, hχ, hi, hb⟩ := paths.shifts p hf fun j => decide (j = i)
      have hs := hχ.sum_one (hnB.sublist ht) (i := i) (by simp) fun j hj => hb j (ht.subset hj)
      have hc := hχ.congr he
      rw [hχ.double, hχ.add, hχ.sum_zero (I := D) (fun j hj => hi j (hd.subset hj)), hs] at hc
      contradiction
  subst T
  have e : addInt (labelSum D) (labelSum []) = labelSum D := by
    funext j; simp [labelSum, addInt, zeroInt]
  rw [e] at he
  refine ⟨D, hd, ?_, he⟩
  intro i hi hflip
  obtain ⟨χ, hχ, hh⟩ := hflip
  have hc := hχ.congr he
  rw [hχ.double, hχ.sum_one (hnI.sublist hd) hi (fun j hj => hh j (hd.subset hj))] at hc
  contradiction

end FJ.Lattices.LongShadows
