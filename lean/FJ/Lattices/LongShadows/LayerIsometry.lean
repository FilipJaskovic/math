import FJ.Lattices.LongShadows.LayerMoment

/-!
# Isometry on the shortest-lift span

On the first layer, the scalar product with any part `z` is the indicator
of the restricted first layer at `z`. Applying the first moment on that
smaller layer gives the bilinear identity on a spanning family.
-/

namespace FJ.Lattices.LongShadows.IntLattice

variable {n : Nat} {L : IntLattice n} {a w z : IntVec n}

/-- Parts span the same subspace as shortest lifts. -/
theorem U_of_parts (L : IntLattice n) {V : RatSubspace n} (hV : IsRatSubspace V)
    (hparts : ∀ p, L.IsPart w p → V (ofInt p)) {u : RatVec n} (hu : L.U w u) : V u := by
  apply hu V hV
  intro x hx
  obtain ⟨⟨p, rfl⟩, hn⟩ := L.mem_shortestLifts.mp hx
  rw [ofInt_sub, ofInt_smul]
  exact hV.sub_mem (hparts w rfl) (hV.smul_mem _ (hparts p (L.part_to_lift_iff.mpr hn)))

namespace LayerTest

variable (t : L.LayerTest a)

/-- Restriction of the first-layer sum to the points pairing to one with `z`. -/
theorem first_restrict (ha : L.ExternalFor a w) (hz : L.IsPart w z) (F : IntVec n → Rat) :
    sumListRat ((L.firstLayer a w).map fun p =>
      t.weight p * L.dotQ (ofInt p) (ofInt z) * F p) =
      sumListRat ((L.firstLayer a z).map fun p => t.weight p * F p) := by
  let l := (L.firstLayer a w).filter fun p => decide (L.dotI p z = 1)
  have he : ∀ p, p ∈ l ↔ p ∈ L.firstLayer a z := by
    intro p
    simp only [l, List.mem_filter, L.mem_firstLayer, decide_eq_true_eq]
    exact (L.firstLayer_part_iff ha.1 ha.2.1 hz).symm
  calc
    _ = sumListRat (l.map fun p => t.weight p * F p) := by
      unfold l
      rw [layer_filter_sum]
      apply sumListRat_map_congr
      intro p hp
      rw [L.dotQ_ofInt]
      rcases (L.mem_firstLayer.mp hp).part_dot ha hz with h | h <;> simp [h]
    _ = _ := sumListRat_map_bij _ _ ((L.firstLayer_nodup a w).filter _) (L.firstLayer_nodup _ _)
      id id (fun p hp => (he p).mp hp) (fun p hp => (he p).mpr hp)
      (fun _ _ => rfl) (fun _ _ => rfl) _ _ (fun _ _ => rfl)

theorem isometry_perp (ha : L.ExternalFor a w) {u v : RatVec n}
    (hu : L.U w u) (hv : ∀ y, L.U a y → L.dotQ y v = 0) :
    sumListRat ((L.firstLayer a w).map fun p =>
      t.weight p * L.dotQ (ofInt p) u * L.dotQ (ofInt p) v) = L.dotQ u v := by
  let V : RatSubspace n := fun x =>
    sumListRat ((L.firstLayer a w).map fun p =>
      t.weight p * L.dotQ (ofInt p) x * L.dotQ (ofInt p) v) = L.dotQ x v
  have hV : IsRatSubspace V := by
    constructor
    · unfold V dotQ
      rw [L.bilin.dot_zero_left]
      apply sumListRat_map_zero
      intro p _
      rw [L.bilin.dot_zero_right, Rat.mul_zero, Rat.zero_mul]
    · intro x y hx hy
      unfold V dotQ at hx hy ⊢
      rw [L.bilin.dot_add_left, ← hx, ← hy, ← sumListRat_map_add]
      apply sumListRat_map_congr
      intro p _
      rw [L.bilin.dot_add_right]
      grind
    · intro c x hx
      unfold V dotQ at hx ⊢
      rw [L.bilin.dot_smul_left, ← hx, ← sumListRat_map_mul_left]
      apply sumListRat_map_congr
      intro p _
      rw [L.bilin.dot_smul_right]
      grind
  apply L.U_of_parts hV _ hu
  intro z hz
  unfold V
  rw [t.first_restrict ha hz (fun p => L.dotQ (ofInt p) v)]
  exact t.first_moment (ha.of_part hz) hv

/-- The signed weighted forms reproduce the inner product on `U w`. -/
theorem isometry (ha : L.ExternalFor a w) {u v : RatVec n} (hu : L.U w u) (hv : L.U w v) :
    sumListRat ((L.firstLayer a w).map fun p =>
      t.weight p * L.dotQ (ofInt p) u * L.dotQ (ofInt p) v) = L.dotQ u v :=
  t.isometry_perp ha hu (fun _ hy => L.U_orth ha.1 ha.2.1 hy hv)

/-- Expansion of an arbitrary linear form on the span, with projected layer points. -/
theorem expand (ha : L.ExternalFor a w) (u : RatVec n) {v : RatVec n} (hv : L.U w v) :
    L.dotQ u v = sumListRat ((L.firstLayer a w).map fun p =>
      t.weight p * L.dotQ u (L.projU w (ofInt p)) * L.dotQ (L.projU w (ofInt p)) v) := by
  rw [← L.projU_dot u hv, ← t.isometry ha (L.projU_mem w u) hv]
  apply sumListRat_map_congr
  intro p _
  rw [L.projU_dot _ hv]
  have h : L.dotQ (ofInt p) (L.projU w u) = L.dotQ u (L.projU w (ofInt p)) :=
    (L.bilin.dot_comm _ _).trans (projSubspace_dot_self_adjoint _ _ _ _)
  rw [h]

end LayerTest
end FJ.Lattices.LongShadows.IntLattice
