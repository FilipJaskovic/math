import FJ.Lattices.LongShadows.CyclesPhase

/-!
# Counting detections by circle characters

To realize the averaging estimate, choose the signs at balanced steps
one at a time. The two choices agree on the preceding subgroup. On a
new label their two supports contribute at least one, or at least two
if the character detects its double. One of the choices therefore
attains the required lower bound on the enlarged subgroup.
-/

namespace FJ.Lattices.LongShadows

open Classical

variable {m k : Nat} {H J : IntVec m → Prop} {I B : List (Fin m)} {i : Fin m}
  {χ δ : IntVec m → Bool} {ψ : IntVec m → Circle}

/-- The positions outside the list of singleton pivots. -/
noncomputable def labelOutside (I : List (Fin m)) : List (Fin m) :=
  (List.finRange m).filter fun i => decide (i ∉ I)

theorem mem_labelOutside : i ∈ labelOutside I ↔ i ∉ I := by
  simp [labelOutside, List.mem_finRange]

theorem labelOutside_nodup (I : List (Fin m)) : (labelOutside I).Nodup :=
  (List.nodup_finRange m).filter _

theorem labelOutside_length (hn : I.Nodup) : I.length + (labelOutside I).length = m := by
  have ha : (I ++ labelOutside I).Nodup := by
    refine List.nodup_append.mpr ⟨hn, labelOutside_nodup _, ?_⟩
    rintro a ha b hb rfl
    exact mem_labelOutside.mp hb ha
  have hsub : List.finRange m ⊆ I ++ labelOutside I := by
    intro i _
    by_cases h : i ∈ I
    · exact List.mem_append.mpr (.inl h)
    · exact List.mem_append.mpr (.inr (mem_labelOutside.mpr h))
  have hl := (List.nodup_finRange m).length_le_of_subset hsub
  have hu := ha.length_le_of_subset (l₂ := List.finRange m) fun j _ => List.mem_finRange j
  simpa only [List.length_append, List.length_finRange] using Nat.le_antisymm hu hl

namespace LabelCounting

private noncomputable def mark (P : Prop) : Int := if P then 1 else 0

private theorem sum_mark {α : Type} (l : List α) (P : α → Prop) [DecidablePred P] :
    sumListInt (l.map fun i => mark (P i)) =
      (((l.filter fun i => decide (P i)).length : Nat) : Int) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, sumListInt_cons, ih]
    by_cases h : P i <;> simp [h, mark, Int.add_comm]

private theorem sum_const {α : Type} (l : List α) (c : Int) :
    sumListInt (l.map fun _ => c) = c * l.length := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, sumListInt_cons, ih, List.length_cons]
    simp [Int.mul_add, Int.add_comm]

private theorem sum_le {α : Type} (l : List α) (f g : α → Int)
    (h : ∀ i ∈ l, f i ≤ g i) : sumListInt (l.map f) ≤ sumListInt (l.map g) := by
  induction l with
  | nil => exact Int.le_refl _
  | cons i l ih =>
    exact Int.add_le_add (h i (by simp)) (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

private def shift (ψ : IntVec m → Circle) (χ : IntVec m → Bool) (x : IntVec m) : Circle :=
  ψ x + LabelSign.phase χ x

private theorem shift_double (ha : ∀ x y, ψ (addInt x y) = ψ x + ψ y)
    (χ : IntVec m → Bool) (x : IntVec m) :
    shift ψ χ x + shift ψ χ x = ψ (smulInt 2 x) := by
  have he : smulInt 2 x = addInt x x := by funext i; simp only [addInt, smulInt]; omega
  have hh : LabelSign.phase χ x + LabelSign.phase χ x = 0 := by
    simp [LabelSign.phase]; split <;> simp
  unfold shift
  rw [he, ha, ← Circle.add_zero (ψ x + ψ x), ← hh]
  ac_rfl

private theorem shift_ne {x : IntVec m} (h : χ x ≠ δ x) :
    shift ψ χ x ≠ shift ψ δ x := by
  intro he
  have h' := Circle.add_left_cancel he
  unfold LabelSign.phase at h'
  cases e : χ x <;> cases f : δ x <;>
    simp [e, f, Circle.half_ne_zero, Ne.symm Circle.half_ne_zero] at h h'

/-- Twice the support on the current subgroup minus the count of labels
and of detected doubles there. -/
private noncomputable def excess (J : IntVec m → Prop) (ψ : IntVec m → Circle)
    (χ : IntVec m → Bool) (i : Fin m) : Int :=
  if J (unitInt i) then
    2 * mark (shift ψ χ (unitInt i) ≠ 0) - 1 - mark (ψ (smulInt 2 (unitInt i)) ≠ 0)
  else 0

private theorem paired_excess (ha : ∀ x y, ψ (addInt x y) = ψ x + ψ y)
    (hj : J (unitInt i))
    (hne : χ (unitInt i) ≠ δ (unitInt i)) : 0 ≤ excess J ψ χ i + excess J ψ δ i := by
  have hs := shift_ne (ψ := ψ) hne
  have hc := shift_double ha χ (unitInt i)
  have hd := shift_double ha δ (unitInt i)
  unfold excess
  rw [if_pos hj, if_pos hj]
  by_cases h1 : shift ψ χ (unitInt i) = 0
  · have h2 : shift ψ δ (unitInt i) ≠ 0 := by intro e; exact hs (h1.trans e.symm)
    rw [h1, Circle.add_zero] at hc
    simp [mark, h1, h2, hc.symm]
  by_cases h2 : shift ψ δ (unitInt i) = 0
  · rw [h2, Circle.add_zero] at hd
    simp [mark, h1, h2, hd.symm]
  simp [mark, h1, h2]
  split <;> omega

private theorem excess_single (h : labelSingle J i) {j : Fin m} (hj : j ≠ i) :
    excess (labelJoin J i) ψ χ j = excess J ψ χ j := by
  have he : labelJoin J i (unitInt j) ↔ J (unitInt j) :=
    ⟨fun hji => hji.elim id fun e => (hj (h j e)).elim, Or.inl⟩
  simp only [excess, he]

private theorem excess_balanced (ha : ∀ x y, ψ (addInt x y) = ψ x + ψ y)
    (hχ : LabelSign H χ) (hδ : LabelSign H δ)
    (he : ∀ x, J x → χ x = δ x) (hi : χ (unitInt i) ≠ δ (unitInt i)) (j : Fin m) :
    excess J ψ χ j + excess J ψ χ j ≤
      excess (labelJoin J i) ψ χ j + excess (labelJoin J i) ψ δ j := by
  by_cases hj : J (unitInt j)
  · have hj' : labelJoin J i (unitInt j) := Or.inl hj
    simp only [excess, hj, hj', if_true, shift, LabelSign.phase, he _ hj, Int.le_refl]
  by_cases hj' : labelJoin J i (unitInt j)
  · have hs : J (subInt (unitInt j) (unitInt i)) := hj'.resolve_left hj
    have hne : χ (unitInt j) ≠ δ (unitInt j) := by
      have eq : unitInt j = addInt (subInt (unitInt j) (unitInt i)) (unitInt i) := by
        funext l; simp only [subInt, addInt]; omega
      rw [eq, hχ.add, hδ.add, he _ hs]
      cases δ (subInt (unitInt j) (unitInt i)) <;> simp [hi]
    have hz : excess J ψ χ j = 0 := if_neg hj
    rw [hz, Int.add_zero]
    exact paired_excess ha hj' hne
  simp [excess, hj, hj']

/-- The allowed shifts may obey additional conditions on later singleton
pivots. They need only realize each assignment on the balanced pivots
seen so far. -/
private theorem choose_shift (paths : LabelPaths H k) (p : LabelPath H J I B)
    (ha : ∀ x y, ψ (addInt x y) = ψ x + ψ y) (O : List (Fin m))
    (hout : ∀ i ∈ I, i ∉ O)
    (A : (IntVec m → Bool) → Prop)
    (fix : ∀ χ, A χ → LabelSign H χ ∧ ∀ i ∈ I, χ (unitInt i) = false)
    (free : ∀ f : Fin m → Bool, ∃ χ, A χ ∧ ∀ i ∈ B, χ (unitInt i) = f i) :
    ∃ χ, A χ ∧ 0 ≤ sumListInt (O.map (excess J ψ χ)) := by
  induction p with
  | start =>
    obtain ⟨χ, hχ, _⟩ := free (fun _ => false)
    refine ⟨χ, hχ, ?_⟩
    rw [sumListInt_map_zero O (excess H ψ χ) (fun j _ => if_neg (paths.no_zero j))]
    exact Int.le_refl _
  | @single J I B i p _ _ h ih =>
    have hout' := fun j (hj : j ∈ I) => hout j (List.mem_cons_of_mem _ hj)
    have fix' : ∀ χ, A χ → LabelSign H χ ∧ ∀ i ∈ I, χ (unitInt i) = false := by
      intro χ hχ
      exact ⟨(fix χ hχ).1, fun j hj => (fix χ hχ).2 j (List.mem_cons_of_mem _ hj)⟩
    obtain ⟨χ, hχ, hsum⟩ := ih hout' fix' free
    refine ⟨χ, hχ, ?_⟩
    rw [sumListInt_map_congr O (g := excess J ψ χ) (fun j hj => excess_single h (by
      rintro rfl; exact hout _ (by simp) hj))]
    exact hsum
  | @balanced J I B i p h _ _ ih =>
    have free' : ∀ f : Fin m → Bool, ∃ χ, A χ ∧ ∀ i ∈ B, χ (unitInt i) = f i := by
      intro f
      obtain ⟨χ, hχ, hf⟩ := free f
      exact ⟨χ, hχ, fun j hj => hf j (List.mem_cons_of_mem _ hj)⟩
    obtain ⟨χ, hχ, hsum⟩ := ih hout fix free'
    obtain ⟨δ, hδ, hd⟩ := free fun j => if j = i then !χ (unitInt i) else χ (unitInt j)
    have hne : χ (unitInt i) ≠ δ (unitInt i) := by
      rw [hd i (by simp)]
      cases χ (unitInt i) <;> simp
    have he : ∀ x, J x → χ x = δ x := by
      intro x hx
      refine p.agree (fix χ hχ).1 (fix δ hδ).1 ?_ ?_ hx
      · intro j hj; rw [(fix χ hχ).2 j hj, (fix δ hδ).2 j hj]
      · intro j hj
        have hji : j ≠ i := by rintro rfl; exact h (p.pivot paths.subgroup (.inr hj))
        rw [hd j (List.mem_cons_of_mem _ hj), if_neg hji]
    have hb := sum_le O _ _ fun j _ => excess_balanced ha (fix χ hχ).1 (fix δ hδ).1 he hne j
    rw [sumListInt_map_add, sumListInt_map_add] at hb
    by_cases hgood : 0 ≤ sumListInt (O.map (excess (labelJoin J i) ψ χ))
    · exact ⟨χ, hχ, hgood⟩
    · exact ⟨δ, hδ, by omega⟩

private theorem excess_count (O : List (Fin m)) (hf : ∀ i, J (unitInt i))
    (hne : 0 ≤ sumListInt (O.map (excess J ψ χ))) :
    O.length + (O.filter fun j => decide (ψ (smulInt 2 (unitInt j)) ≠ 0)).length ≤
      2 * (O.filter fun j => decide (shift ψ χ (unitInt j) ≠ 0)).length := by
  let f := fun j => mark (shift ψ χ (unitInt j) ≠ 0)
  let g := fun j => mark (ψ (smulInt 2 (unitInt j)) ≠ 0)
  have he : excess J ψ χ = fun j => 2 * f j - 1 - g j := by
    funext j
    exact if_pos (hf j)
  rw [he, sumListInt_map_sub, sumListInt_map_sub, sumListInt_map_mul_left, sum_const] at hne
  unfold f g at hne
  rw [sum_mark, sum_mark] at hne
  omega

/-- Each test misses just one singleton pivot. The global support bound
then leaves room for at most two detections among the other labels. -/
private theorem at_most_two (paths : LabelPaths H k) (hm : m = 3*k)
    (bound : LabelSupportBound H k) (p : LabelPath H J I B) (hf : ∀ i, J (unitInt i))
    (probe : LabelProbe H J I i ψ) :
    ((labelOutside I).filter fun j => decide (ψ (smulInt 2 (unitInt j)) ≠ 0)).length ≤ 2 := by
  have hall := p.full paths.subgroup hf
  have ha := fun x y => probe.add (hall x) (hall y)
  let A := fun χ => LabelSign H χ ∧ ∀ j ∈ I, χ (unitInt j) = false
  have free : ∀ f : Fin m → Bool, ∃ χ, A χ ∧ ∀ i ∈ B, χ (unitInt i) = f i := by
    intro f
    obtain ⟨χ, hχ, hi, hb⟩ := paths.shifts p hf f
    exact ⟨χ, ⟨hχ, hi⟩, hb⟩
  have hout := fun j (hj : j ∈ I) => fun h => mem_labelOutside.mp h hj
  obtain ⟨χ, ⟨hχ, hi⟩, he⟩ := choose_shift paths p ha (labelOutside I) hout A (fun _ h => h) free
  have lower := excess_count _ hf he
  have hbound := bound (shift ψ χ) (by
    intro x y
    unfold shift
    rw [ha, hχ.phase_add]
    ac_rfl) (by intro x hx; simp [shift, probe.vanish x hx, LabelSign.phase, hχ.vanish x hx])
  have hn := (p.nodup paths.subgroup).1
  let O := (labelOutside I).filter fun j => decide (shift ψ χ (unitInt j) ≠ 0)
  let S := (List.finRange m).filter fun j => decide (shift ψ χ (unitInt j) ≠ 0)
  have hno : (I ++ O).Nodup := by
    refine List.nodup_append.mpr ⟨hn, (labelOutside_nodup I).filter _, ?_⟩
    rintro a ha b hb rfl
    exact mem_labelOutside.mp (List.mem_filter.mp hb).1 ha
  have sub : I ++ O ⊆ i :: S := by
    intro j hj
    by_cases hji : j = i
    · exact List.mem_cons.mpr (.inl hji)
    refine List.mem_cons.mpr (.inr (List.mem_filter.mpr ⟨List.mem_finRange _, ?_⟩))
    rcases List.mem_append.mp hj with hj | hj
    · apply decide_eq_true
      simp [shift, LabelSign.phase, hi j hj, probe.zero_iff j hj, hji]
    · exact (List.mem_filter.mp hj).2
  have upper := hno.length_le_of_subset sub
  rw [List.length_append, List.length_cons] at upper
  have nc := paths.count p hf
  have nl := labelOutside_length hn
  unfold O S at upper
  omega

private theorem double_count (D O : List (Fin m)) (P : Fin m → Prop) (R : Fin m → Fin m → Prop)
    [DecidablePred P] [∀ i, DecidablePred (R i)]
    (rows : ∀ i ∈ D, (O.filter fun x => decide (R i x)).length ≤ 2)
    (cols : ∀ x ∈ O, P x → ∃ i j, i ≠ j ∧ i ∈ D ∧ j ∈ D ∧ R i x ∧ R j x) :
    (O.filter fun x => decide (P x)).length ≤ D.length := by
  let a := fun i x => mark (R i x)
  have hr : ∀ i ∈ D, sumListInt (O.map (a i)) ≤ 2 := by
    intro i hi
    unfold a
    rw [sum_mark]
    exact Int.ofNat_le.mpr (rows i hi)
  have hc : ∀ x ∈ O, 2 * mark (P x) ≤ sumListInt (D.map fun i => a i x) := by
    intro x hx
    unfold a
    rw [sum_mark]
    by_cases hp : P x
    · obtain ⟨i, j, hne, hi, hj, h1, h2⟩ := cols x hx hp
      have hn : [i,j].Nodup := by simp [hne]
      have hsub : [i,j] ⊆ D.filter fun i => decide (R i x) := by
        intro l hl
        rcases List.mem_cons.mp hl with rfl | hl
        · exact List.mem_filter.mpr ⟨hi, decide_eq_true h1⟩
        · have e := List.mem_singleton.mp hl
          subst l; exact List.mem_filter.mpr ⟨hj, decide_eq_true h2⟩
      simp only [mark, if_pos hp, Int.mul_one]
      exact Int.ofNat_le.mpr (hn.length_le_of_subset hsub)
    · simp [mark, hp]
  have upper := sum_le D _ (fun _ => 2) hr
  have lower := sum_le O _ _ hc
  rw [sum_const] at upper
  rw [sumListInt_map_mul_left, sum_mark] at lower
  have he := sumListInt_map_swap D O a
  change sumListInt (D.map fun i => sumListInt (O.map fun b => a i b)) ≤ 2 * D.length at upper
  rw [he] at upper
  omega

end LabelCounting

/-- The nonbinary labels outside the singleton list are bounded in number
by those singleton pivots which cannot be flipped individually. -/
theorem LabelPaths.high_order_bound (paths : LabelPaths H k) (hm : m = 3*k)
    (bound : LabelSupportBound H k) (p : LabelPath H J I B) (hf : ∀ i, J (unitInt i)) :
    ((labelOutside I).filter fun j => decide (¬ H (smulInt 2 (unitInt j)))).length ≤
      (I.filter fun i => decide (¬ LabelCanFlip H I i)).length := by
  obtain ⟨Ψ, hp⟩ := paths.probes p hf
  apply LabelCounting.double_count _ _ (fun j => ¬ H (smulInt 2 (unitInt j))) (fun i j => Ψ i (smulInt 2 (unitInt j)) ≠ 0)
  · intro i hi
    exact LabelCounting.at_most_two paths hm bound p hf (hp i (List.mem_filter.mp hi).1)
  · intro j _ hj
    obtain ⟨a, b, hab, ha, hb, hna, hnb, h1, h2⟩ := paths.detect_twice p hf hp hj
    exact ⟨a, b, hab, List.mem_filter.mpr ⟨ha, decide_eq_true hna⟩,
      List.mem_filter.mpr ⟨hb, decide_eq_true hnb⟩, h1, h2⟩

end FJ.Lattices.LongShadows
