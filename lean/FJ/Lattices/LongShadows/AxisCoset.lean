import FJ.Lattices.LongShadows.AxisTrack

/-!
# Counting the labels removed in a step

We keep the positions, including repeated labels. The pivot itself has
positive sign in the extension used for counting. Changing the pivot to
a negative member of its coset exchanges the two signs on the whole coset.
-/
namespace FJ.Lattices.LongShadows.IntLattice

open Classical

variable {m n : Nat} {J : IntVec m → Prop} {i j : Fin m}

namespace Axis

/-- All positions whose labels are in the pivot coset. -/
noncomputable def coset (J : IntVec m → Prop) (i : Fin m) : List (Fin m) :=
  (List.finRange m).filter fun j => decide (J (subInt (unitInt j) (unitInt i)))

/-- Negatives for the extension taking the pivot to one. -/
noncomputable def negatives (J : IntVec m → Prop) (α : IntVec m → Int) (i : Fin m) : Nat :=
  ((coset J i).filter fun j => decide (α (subInt (unitInt j) (unitInt i)) = -1)).length

theorem mem_coset : j ∈ coset J i ↔ J (subInt (unitInt j) (unitInt i)) := by
  simp [coset, List.mem_finRange]

theorem coset_nodup (J : IntVec m → Prop) (i : Fin m) : (coset J i).Nodup :=
  (List.nodup_finRange _).filter _

theorem self_mem (h : IsIntSubgroup J) (i : Fin m) : i ∈ coset J i := by
  rw [mem_coset, show subInt (unitInt i) (unitInt i) = zeroInt m from
    funext (fun k => by simp [subInt, zeroInt])]
  exact h.zero_mem

theorem coset_pos (h : IsIntSubgroup J) (i : Fin m) : 0 < (coset J i).length :=
  List.length_pos_iff.mpr (fun he => by have := self_mem h i; rw [he] at this; cases this)

theorem coset_single (h : IsIntSubgroup J) (i : Fin m) :
    labelSingle J i ↔ (coset J i).length = 1 := by
  constructor
  · intro hs
    have hu : coset J i ⊆ [i] := fun j hj =>
      List.mem_singleton.mpr (hs j (mem_coset.mp hj))
    have ht : (coset J i).length ≤ 1 := (coset_nodup _ _).length_le_of_subset hu
    have := coset_pos h i
    omega
  · intro hl j hj
    obtain ⟨k, hk⟩ := List.length_eq_one_iff.mp hl
    have hi := self_mem h i
    have hj' := mem_coset.mpr hj
    rw [hk, List.mem_singleton] at hi hj'
    exact hj'.trans hi.symm

theorem fresh (h : IsIntSubgroup J) (hi : ¬J (unitInt i)) (hj : j ∈ coset J i) :
    ¬J (unitInt j) := by
  intro hm
  have he : subInt (unitInt j) (subInt (unitInt j) (unitInt i)) = unitInt i := by
    funext k
    simp only [subInt]
    omega
  exact hi (he ▸ h.sub_mem hm (mem_coset.mp hj))

theorem double_mem (h : IsIntSubgroup J) (h₂ : J (smulInt 2 (unitInt i)))
    (hj : j ∈ coset J i) : J (smulInt 2 (unitInt j)) := by
  have he : addInt (smulInt 2 (subInt (unitInt j) (unitInt i))) (smulInt 2 (unitInt i)) =
      smulInt 2 (unitInt j) := by
    funext k
    simp only [addInt, subInt, smulInt]
    omega
  rw [← he]
  exact h.add_mem (h.smul_mem _ (mem_coset.mp hj)) h₂

private theorem diff_iff (h : IsIntSubgroup J) (hj : j ∈ coset J i) (x : IntVec m) :
    J (subInt x (unitInt j)) ↔ J (subInt x (unitInt i)) := by
  have hd := mem_coset.mp hj
  constructor
  · intro hx
    have he : addInt (subInt x (unitInt j)) (subInt (unitInt j) (unitInt i)) =
        subInt x (unitInt i) := by
      funext k; simp only [addInt, subInt]; omega
    exact he ▸ h.add_mem hx hd
  · intro hx
    have he : subInt (subInt x (unitInt i)) (subInt (unitInt j) (unitInt i)) =
        subInt x (unitInt j) := by
      funext k; simp only [subInt]; omega
    exact he ▸ h.sub_mem hx hd

theorem coset_eq (h : IsIntSubgroup J) (hj : j ∈ coset J i) :
    coset J j = coset J i := by
  apply List.filter_congr
  intro k _
  exact decide_eq_decide.mpr (diff_iff h hj _)

theorem join_eq (h : IsIntSubgroup J) (hj : j ∈ coset J i) :
    labelJoin J j = labelJoin J i := by
  funext x
  unfold labelJoin
  rw [diff_iff h hj x]

theorem some_negative {α : IntVec m → Int} (hn : 0 < negatives J α i) :
    ∃ j ∈ coset J i, α (subInt (unitInt j) (unitInt i)) = -1 := by
  obtain ⟨j, hj⟩ := List.exists_mem_of_length_pos hn
  obtain ⟨hm, he⟩ := List.mem_filter.mp hj
  exact ⟨j, hm, of_decide_eq_true he⟩

private theorem count_opposites {p q : Fin m → Bool} (l : List (Fin m))
    (h : ∀ i ∈ l, p i = !(q i)) :
    (l.filter p).length + (l.filter q).length = l.length := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have h₀ := h i List.mem_cons_self
    have h₁ := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    cases he : q i <;> simp [h₀, he] <;> omega

theorem negatives_flip {L : IntLattice n} (A : AxisMap L J) (ξ : SignChar n)
    (hj : j ∈ coset J i) (hn : A.sign ξ (subInt (unitInt j) (unitInt i)) = -1) :
    negatives J (A.sign ξ) j + negatives J (A.sign ξ) i = (coset J i).length := by
  unfold negatives
  rw [coset_eq A.subgroup hj]
  apply count_opposites
  intro k hk
  have he : subInt (unitInt k) (unitInt j) =
      subInt (subInt (unitInt k) (unitInt i)) (subInt (unitInt j) (unitInt i)) := by
    funext l; simp only [subInt]; omega
  rw [he, A.sign_sub ξ (mem_coset.mp hk) (mem_coset.mp hj), hn]
  rcases A.pm ξ (subInt (unitInt k) (unitInt i)) with h | h <;> rw [h] <;> decide

end Axis

namespace AxisMap.Tracks

open Axis

variable {r s : Nat} {L : IntLattice n} {a b w : IntVec n}
  {ξ : SignChar n} {T : L.LeadingList a b w r} {A : AxisMap L J}
  (h : A.Tracks T) {p : Fin r} (hi : ¬J (unitInt i)) (he : T.f p = A.F (unitInt i))
  (P : L.ProjectStep a b w (T.f p) ξ)
  {S : P.M.LeadingList P.A P.B P.residual s} (rem : T.Removal p P S)

/-- On the pivot coset the projected coordinates are integral. -/
private def projected (A : AxisMap L J) (P : L.ProjectStep a b w (T.f p) ξ)
    (j : Fin m) : IntVec P.r := fun k => (P.proj (A.F (unitInt j)) k).num

include hi he

private theorem projected_eq (hj : j ∈ coset J i) :
    ofInt (projected A P j) = P.proj (A.F (unitInt j)) := by
  obtain ⟨t, ht⟩ := (A.projected_integral hi he P.toAxisProjection _).mp
    (Or.inr (mem_coset.mp hj))
  unfold projected
  rw [← ht]
  rfl

private theorem projected_pivot : projected A P i = zeroInt P.r := by
  apply ofInt_inj
  rw [projected_eq hi he P (self_mem A.subgroup i), ← he, P.proj_v, ofInt_zero]

private theorem proj_unique {k : Fin m} (hj : j ∈ coset J i) (hne : j ≠ i)
    (hk : k ∈ coset J i) (eq : projected A P j = projected A P k) : j = k := by
  have hd : P.M.dotQ (P.proj (A.F (unitInt k))) (P.proj (A.F (unitInt j))) = 1 := by
    rw [← projected_eq hi he P hk, ← eq, projected_eq hi he P hj, P.proj_dot_emb,
      A.emb_proj_other hi he P.toAxisProjection hne]
    exact A.norm (Axis.fresh A.subgroup hi hj)
  rw [P.proj_dot_emb, A.emb_proj_other hi he P.toAxisProjection hne] at hd
  by_cases hjk : j = k
  · exact hjk
  rw [A.orth (Axis.fresh A.subgroup hi hj) (Ne.symm hjk)] at hd
  contradiction

include h rem

private theorem projected_perm :
    ((coset J i).map (projected A P)).Perm (zeroInt P.r :: P.M.activeUnits P.W) := by
  have hn : ((coset J i).map (projected A P)).Nodup := by
    apply nodup_map_on (coset_nodup _ _)
    intro j hj k hk heq
    by_cases hji : j = i
    · by_cases hki : k = i
      · exact hji.trans hki.symm
      · exact (proj_unique hi he P hk hki hj heq.symm).symm
    · exact proj_unique hi he P hj hji hk heq
  have hu : (zeroInt P.r :: P.M.activeUnits P.W).Nodup := by
    refine List.nodup_cons.mpr ⟨?_, P.M.activeUnits_nodup _⟩
    intro hm
    have hz := (P.M.mem_activeUnits.mp hm).2
    have h₀ := (P.M.normI_eq_zero_iff _).mpr (rfl : zeroInt P.r = _)
    omega
  apply (List.perm_ext_iff_of_nodup hn hu).mpr
  intro t
  rw [List.mem_map, List.mem_cons]
  constructor
  · rintro ⟨j, hj, rfl⟩
    by_cases hji : j = i
    · subst j
      exact Or.inl (projected_pivot hi he P)
    obtain ⟨u, hu', he'⟩ := h.coset_unit hi he P
      (Axis.fresh A.subgroup hi hj) (mem_coset.mp hj) hji
    have heq := ofInt_inj ((projected_eq hi he P hj).trans he')
    exact Or.inr (heq.symm ▸ hu')
  · rintro (rfl | ht)
    · exact ⟨i, self_mem A.subgroup i, projected_pivot hi he P⟩
    · obtain ⟨j, hj, _, he'⟩ := h.unit_source hi he P rem ht
      have hm := mem_coset.mpr hj
      exact ⟨j, hm, ofInt_inj ((projected_eq hi he P hm).trans he')⟩

/-- The two counts used in the sharp step are the coset size and the
number of negatives relative to its chosen pivot. -/
theorem counts : P.stepLength = (coset J i).length ∧
    P.stepNeg = negatives J (A.sign ξ) i := by
  have hperm := h.projected_perm hi he P rem
  constructor
  · simpa only [ProjectStep.stepLength, List.length_map, List.length_cons] using
      hperm.length_eq.symm
  · let f := fun t => decide (P.χ₀.val t = -1)
    have hcount := (hperm.filter f).length_eq.symm
    have hz : f (zeroInt P.r) = false := by simp [f, P.χ₀.val_zero]
    rw [List.filter_cons, hz, if_neg (by decide), List.filter_map, List.length_map] at hcount
    refine hcount.trans (congrArg List.length (List.filter_congr ?_))
    intro j hj
    have heq : P.χ₀.val (projected A P j) = A.sign ξ (subInt (unitInt j) (unitInt i)) := by
      by_cases hji : j = i
      · subst j
        rw [projected_pivot hi he P, P.χ₀.val_zero, show subInt (unitInt i) (unitInt i) =
          zeroInt m from funext (fun k => by simp [subInt, zeroInt]), A.sign_zero]
      · exact A.positive_sign hi he P (Axis.fresh A.subgroup hi hj) hji (projected_eq hi he P hj)
    simp only [Function.comp_apply, f, heq]

end AxisMap.Tracks
end FJ.Lattices.LongShadows.IntLattice
