import FJ.Lattices.LongShadows.LayerIsometry

/-!
# Matches between first layers

Across families scalar products are bits. The first moment proves that
the total weight of the matches is one. A matching difference is a part
of the signed difference of the two external vectors, so it annihilates
the entire remaining span.
-/

namespace FJ.Lattices.LongShadows.IntLattice

variable {n : Nat} {L : IntLattice n}
variable {a b c w p q r : IntVec n}

theorem layer_pair_swap (L : IntLattice n) (hs : L.IsShortest (addInt (addInt a b) w)) :
    L.IsShortest (addInt (addInt b a) w) := by
  rwa [show addInt b a = addInt a b by funext i; simp [addInt, Int.add_comm]]

theorem layer_pair_partition (L : IntLattice n) (haw : L.dotI a w = 0) (hab : L.dotI a b = 0)
    (hs : L.IsShortest (addInt (addInt a b) w)) :
    L.IsShortest (addInt a (addInt b w)) ∧ L.dotI a (addInt b w) = 0 := by
  constructor
  · rwa [show addInt a (addInt b w) = addInt (addInt a b) w by
      funext i; simp only [addInt]; omega]
  · rw [L.dotI_add_right, hab, haw]; rfl

/-- Flip the second external vector before taking its difference with the first. -/
theorem layer_diff_partition (L : IntLattice n) (haw : L.dotI a w = 0) (hbw : L.dotI b w = 0)
    (hab : L.dotI a b = 0) (hs : L.IsShortest (addInt (addInt a b) w)) :
    L.IsShortest (addInt (subInt a b) w) ∧ L.dotI (subInt a b) w = 0 := by
  have h : L.dotI (subInt a b) w = 0 := by rw [L.dotI_sub_left, haw, hbw]; rfl
  refine ⟨IsShortest.of_sameMod2_eq_norm L hs ?_ ?_, h⟩
  · refine ⟨b, ?_⟩
    funext i; simp only [addInt, subInt, smulInt]; omega
  · rw [L.normI_add, h, L.normI_sub, L.normI_add (addInt a b), L.dotI_add_left,
      L.normI_add a, haw, hbw, hab]
    omega

namespace FirstLayer

/-- A point of one family is perpendicular to every vector in the other external span. -/
theorem orth_external (hq : L.FirstLayer b w q) (ha : L.ExternalFor a w)
    (hab : L.dotI a b = 0) (hs : L.IsShortest (addInt (addInt a b) w))
    {u : RatVec n} (hu : L.U a u) : L.dotQ u (ofInt q) = 0 := by
  obtain ⟨hs', h⟩ := L.layer_pair_partition ha.2.1 hab hs
  exact L.U_orth hs' h hu (L.U_of_part hq.1)

theorem dotI_external (hq : L.FirstLayer b w q) (ha : L.ExternalFor a w)
    (hab : L.dotI a b = 0) (hs : L.IsShortest (addInt (addInt a b) w)) :
    L.dotI a q = 0 := by
  obtain ⟨hs', h⟩ := L.layer_pair_partition ha.2.1 hab hs
  exact L.dotI_orth_part hs' h hq.1

theorem cross_dot (hp : L.FirstLayer a w p) (hq : L.FirstLayer b w q)
    (ha : L.ExternalFor a w) (hb : L.ExternalFor b w) (hab : L.dotI a b = 0)
    (hs : L.IsShortest (addInt (addInt a b) w)) :
    L.dotI p q = 0 ∨ L.dotI p q = 1 := by
  obtain ⟨hs₁, h₁⟩ := L.layer_pair_partition ha.2.1 hab hs
  obtain ⟨hs₂, h₂⟩ := L.layer_pair_partition hb.2.1 ((L.dotI_comm b a).trans hab) (L.layer_pair_swap hs)
  have hq' := L.part_lift_right hs₁ h₁ hq.1
  rw [show addInt a (addInt b w) = addInt b (addInt a w) by
    funext i; simp only [addInt]; omega] at hq'
  have h₀ := L.parts_dot_nonneg hs₂ (L.part_lift_right hs₂ h₂ hp.1) hq'
  have hcomp := L.parts_dot_nonneg hs₂ (L.part_lift_right hs₂ h₂ (L.isPart_complement hp.1)) hq'
  rw [L.dotI_sub_left, L.dotI_add_left, hq.dotI_external ha hab hs, L.dotI_comm w q, hq.2] at hcomp
  omega

theorem diff_part (hp : L.FirstLayer a w p) (hq : L.FirstLayer b w q)
    (ha : L.ExternalFor a w) (hb : L.ExternalFor b w) (hab : L.dotI a b = 0)
    (hs : L.IsShortest (addInt (addInt a b) w)) (hm : L.dotI p q = 1) :
    L.IsPart (subInt a b) (subInt p q) := by
  have hbp := hp.dotI_external hb ((L.dotI_comm b a).trans hab) (L.layer_pair_swap hs)
  unfold IsPart
  rw [L.dotI_sub_left, L.dotI_sub_right, L.dotI_sub_right, hbp, hq.dotI_external ha hab hs,
    L.normI_sub, hp.norm, hq.norm, hm]
  omega

/-- A match is invisible to every remaining orthogonal summand, even
when that summand is larger than the part used to find the match. -/
theorem agree_on_remainder (hp : L.FirstLayer a w p) (hq : L.FirstLayer b w q)
    (ha : L.ExternalFor a w) (hb : L.ExternalFor b w) (hab : L.dotI a b = 0)
    (hs : L.IsShortest (addInt (addInt a b) w)) (hm : L.dotI p q = 1)
    (hac : L.dotI a c = 0) (hbc : L.dotI b c = 0) (hsc : L.IsShortest (addInt (addInt a b) c))
    {u : RatVec n} (hu : L.U c u) : L.dotQ (ofInt p) u = L.dotQ (ofInt q) u := by
  obtain ⟨hs', h⟩ := L.layer_diff_partition hac hbc hab hsc
  have h₀ := L.U_orth hs' h (L.U_of_part (hp.diff_part hq ha hb hab hs hm)) hu
  unfold dotQ at h₀ ⊢
  rw [ofInt_sub, L.bilin.dot_sub_left] at h₀
  grind

theorem projU_eq_of_match (hp : L.FirstLayer a w p) (hq : L.FirstLayer b w q)
    (ha : L.ExternalFor a w) (hb : L.ExternalFor b w) (hab : L.dotI a b = 0)
    (hs : L.IsShortest (addInt (addInt a b) w)) (hm : L.dotI p q = 1) :
    L.projU w (ofInt p) = L.projU w (ofInt q) :=
  L.projU_eq_iff.mpr (fun _ hu => hp.agree_on_remainder hq ha hb hab hs hm ha.2.1 hb.2.1 hs hu)

theorem third_dot (hp : L.FirstLayer a w p) (hq : L.FirstLayer b w q) (hr : L.FirstLayer c w r)
    (ha : L.ExternalFor a w) (hb : L.ExternalFor b w) (hab : L.dotI a b = 0)
    (hs : L.IsShortest (addInt (addInt a b) w)) (hm : L.dotI p q = 1)
    (hac : L.dotI a c = 0) (hbc : L.dotI b c = 0)
    (hsc : L.IsShortest (addInt (addInt a b) (addInt c w))) :
    L.dotI p r = L.dotI q r := by
  have h₁ : L.dotI a (addInt c w) = 0 := by rw [L.dotI_add_right, hac, ha.2.1]; rfl
  have h₂ : L.dotI b (addInt c w) = 0 := by rw [L.dotI_add_right, hbc, hb.2.1]; rfl
  have h := hp.agree_on_remainder hq ha hb hab hs hm h₁ h₂ hsc (L.U_of_part hr.1)
  rw [L.dotQ_ofInt, L.dotQ_ofInt] at h
  exact Rat.intCast_inj.mp h

end FirstLayer

/-- Matches of a given point have total weight one, for any normalized test. -/
theorem LayerTest.match_mass (t : L.LayerTest a) (hq : L.FirstLayer b w q)
    (ha : L.ExternalFor a w) (hb : L.ExternalFor b w) (hab : L.dotI a b = 0)
    (hs : L.IsShortest (addInt (addInt a b) w)) :
    sumListRat ((L.firstLayer a w).map fun p =>
      if L.dotI p q = 1 then t.weight p else 0) = 1 := by
  have h := t.first_moment ha (v := ofInt q) (fun _ hu => hq.orth_external ha hab hs hu)
  rw [L.dotQ_ofInt, L.dotI_comm, hq.2] at h
  refine Eq.trans (sumListRat_map_congr _ ?_) h
  intro p hp
  rw [L.dotQ_ofInt]
  rcases (L.mem_firstLayer.mp hp).cross_dot hq ha hb hab hs with h' | h' <;> simp [h']

/-- Existence of a match uses total weight, with no positivity assumption on the summands. -/
theorem FirstLayer.match_exists (hp : L.FirstLayer a w p)
    (ha : L.ExternalFor a w) (hb : L.ExternalFor b w) (hab : L.dotI a b = 0)
    (hs : L.IsShortest (addInt (addInt a b) w)) :
    ∃ q, L.FirstLayer b w q ∧ L.dotI p q = 1 ∧ L.projU w (ofInt p) = L.projU w (ofInt q) := by
  obtain ⟨t⟩ := L.exists_layerTest hb.left_shortest
  have hm := t.match_mass hp hb ha ((L.dotI_comm b a).trans hab) (L.layer_pair_swap hs)
  apply Classical.byContradiction
  intro hne
  have h₀ : sumListRat ((L.firstLayer b w).map fun q =>
      if L.dotI q p = 1 then t.weight q else 0) = 0 := by
    apply sumListRat_map_zero
    intro q hq
    have hq' := L.mem_firstLayer.mp hq
    rw [L.dotI_comm q p]
    split
    · rename_i h
      exact False.elim (hne ⟨q, hq', h, hp.projU_eq_of_match hq' ha hb hab hs h⟩)
    · rfl
  rw [hm] at h₀
  grind

end FJ.Lattices.LongShadows.IntLattice
