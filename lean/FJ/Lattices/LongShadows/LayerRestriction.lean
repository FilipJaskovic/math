import FJ.Lattices.LongShadows.LayerSpace

/-!
# Restricting an external part

Replacing the complementary part by any of its subparts preserves
externality. The first layer at that subpart is cut out of the original
first layer by a single scalar product.
-/

namespace FJ.Lattices.LongShadows.IntLattice

variable {n : Nat} (L : IntLattice n)
variable {a b w z p q : IntVec n}

/-- Orthogonality to the complementary part holds for all subparts. -/
theorem dotI_part_orth (hs : L.IsShortest (addInt a w)) (h : L.dotI a w = 0)
    (hp : L.IsPart a p) : L.dotI p w = 0 :=
  L.parts_orth hs h hp (q := w) rfl

theorem dotI_orth_part (hs : L.IsShortest (addInt a w)) (h : L.dotI a w = 0)
    (hp : L.IsPart w p) : L.dotI a p = 0 :=
  L.parts_orth hs h (p := a) rfl hp

/-- Layer zero is exactly the family of parts of the external vector. -/
theorem part_zero_layer_iff (hs : L.IsShortest (addInt a w)) (h : L.dotI a w = 0) :
    L.IsPart (addInt a w) p ∧ L.dotI p w = 0 ↔ L.IsPart a p := by
  constructor
  · rintro ⟨hp, h0⟩
    unfold IsPart at *
    rwa [L.dotI_add_left, L.dotI_comm w p, h0, Int.add_zero] at hp
  · intro hp
    have h0 := L.dotI_part_orth hs h hp
    refine ⟨?_, h0⟩
    unfold IsPart
    rw [L.dotI_add_left, L.dotI_comm w p, h0, Int.add_zero]
    exact hp

theorem part_lift_left (hs : L.IsShortest (addInt a w)) (h : L.dotI a w = 0)
    (hp : L.IsPart a p) : L.IsPart (addInt a w) p :=
  ((L.part_zero_layer_iff hs h).mpr hp).1

theorem part_lift_right (hs : L.IsShortest (addInt a w)) (h : L.dotI a w = 0)
    (hp : L.IsPart w p) : L.IsPart (addInt a w) p := by
  unfold IsPart
  rw [L.dotI_add_left, L.dotI_orth_part hs h hp, Int.zero_add]
  exact hp

theorem layer_bounds (hs : L.IsShortest (addInt a w)) (h : L.dotI a w = 0)
    (hp : L.IsPart (addInt a w) p) : 0 ≤ L.dotI p w ∧ L.dotI p w ≤ L.normI w := by
  have hw : L.IsPart (addInt a w) w := L.part_lift_right hs h rfl
  have h0 := L.parts_dot_nonneg hs (L.isPart_complement hp) hw
  rw [L.dotI_sub_left, L.dotI_add_left, h] at h0
  refine ⟨L.parts_dot_nonneg hs hp hw, ?_⟩
  change _ ≤ L.dotI w w
  omega

/-- The opposite extreme layer is the translate by `w` of layer zero. -/
theorem part_top_layer_iff (hs : L.IsShortest (addInt a w)) (h : L.dotI a w = 0) :
    L.IsPart (addInt a w) p ∧ L.dotI p w = L.normI w ↔ L.IsPart a (subInt p w) := by
  constructor
  · rintro ⟨hp, htop⟩
    unfold IsPart at *
    rw [L.dotI_sub_right, L.normI_sub]
    rw [L.dotI_add_left, L.dotI_comm w p] at hp
    omega
  · intro hp
    have h0 := L.dotI_part_orth hs h hp
    rw [L.dotI_sub_left] at h0
    have htop : L.dotI p w = L.normI w := by change _ = L.dotI w w; omega
    refine ⟨?_, htop⟩
    unfold IsPart at *
    rw [L.dotI_sub_right, L.normI_sub] at hp
    rw [L.dotI_add_left, L.dotI_comm w p]
    omega

/-- The partition `a + w` may be regrouped as `(a + z) + (w - z)`. -/
theorem restrict_partition (hs : L.IsShortest (addInt a w)) (h : L.dotI a w = 0)
    (hz : L.IsPart w z) :
    L.IsShortest (addInt (addInt a z) (subInt w z)) ∧ L.dotI (addInt a z) (subInt w z) = 0 := by
  have he : addInt (addInt a z) (subInt w z) = addInt a w := by
    funext j; simp only [addInt, subInt]; omega
  refine ⟨he.symm ▸ hs, ?_⟩
  rw [L.dotI_add_left, L.dotI_orth_part hs h (L.isPart_complement hz), (L.isPart_iff_orth _ _).mp hz]
  rfl

theorem restrict_shortest (hs : L.IsShortest (addInt a w)) (h : L.dotI a w = 0)
    (hz : L.IsPart w z) : L.IsShortest (addInt a z) :=
  L.partition_sub_shortest_left (L.restrict_partition hs h hz).1 (L.restrict_partition hs h hz).2

/-- Restricting a family retains exactly the points whose product with `z` is one. -/
theorem firstLayer_part_iff (hs : L.IsShortest (addInt a w)) (h : L.dotI a w = 0)
    (hz : L.IsPart w z) :
    L.FirstLayer a z p ↔ L.FirstLayer a w p ∧ L.dotI p z = 1 := by
  have he : addInt (addInt a z) (subInt w z) = addInt a w := by
    funext j; simp only [addInt, subInt]; omega
  obtain ⟨hs', h'⟩ := L.restrict_partition hs h hz
  have hface := L.part_zero_layer_iff (p := p) hs' h'
  rw [he, L.dotI_sub_right] at hface
  unfold FirstLayer
  rw [← hface]
  constructor
  · rintro ⟨⟨hp, h0⟩, h1⟩
    exact ⟨⟨hp, by omega⟩, h1⟩
  · rintro ⟨⟨hp, h0⟩, h1⟩
    exact ⟨⟨hp, by omega⟩, h1⟩

theorem U_mono_of_part (hs : L.IsShortest w) (hz : L.IsPart w z)
    {v : RatVec n} (hv : L.U z v) : L.U w v := by
  have he : addInt z (subInt w z) = w := by funext j; simp [addInt, subInt]; omega
  have hs' : L.IsShortest (addInt z (subInt w z)) := he.symm ▸ hs
  have h' := (L.isPart_iff_orth _ _).mp hz
  apply hv _ (L.isSubspace_U w)
  intro x hx
  have ht := (L.partition_sub_orth hs' h' hx (L.self_mem_shortestLifts (subInt w z))).2
  rw [he] at ht
  have hsub := (L.isSubspace_U w).sub_mem (L.U_of_lift ht) (L.U_of_part (L.isPart_complement hz))
  rw [← ofInt_sub, show subInt (addInt x (subInt w z)) (subInt w z) = x by
    funext j; simp [addInt, subInt]] at hsub
  exact hsub

variable {L}

/-- An external part remains external after restricting the complementary part. -/
theorem ExternalFor.of_part (ha : L.ExternalFor a w) (hz : L.IsPart w z) :
    L.ExternalFor a z := by
  have hs := L.restrict_shortest ha.1 ha.2.1 hz
  have h := L.dotI_orth_part ha.1 ha.2.1 hz
  refine ⟨hs, h, Nat.le_antisymm ?_ (L.loss_mono hs h)⟩
  obtain ⟨hs', h'⟩ := L.restrict_partition ha.1 ha.2.1 hz
  have hm := L.loss_mono hs' h'
  rw [show addInt (addInt a z) (subInt w z) = addInt a w by
    funext j; simp only [addInt, subInt]; omega, ha.2.2] at hm
  exact hm

theorem FirstLayer.part_dot (hp : L.FirstLayer a w p) (ha : L.ExternalFor a w)
    (hz : L.IsPart w z) : L.dotI p z = 0 ∨ L.dotI p z = 1 := by
  have h₁ := L.parts_dot_nonneg ha.1 hp.1 (L.part_lift_right ha.1 ha.2.1 hz)
  have h₂ := L.parts_dot_nonneg ha.1 hp.1
    (L.part_lift_right ha.1 ha.2.1 (L.isPart_complement hz))
  rw [L.dotI_sub_right, hp.2] at h₂
  omega

end FJ.Lattices.LongShadows.IntLattice
