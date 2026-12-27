import FJ.Lattices.LongShadows.Lattice

/-!
# Unit factors of a shortest class

An active unit has a unique orientation as a part of the reference lift.
Subtracting it keeps the ambient lattice fixed. The remaining shortest
lifts lie in the perpendicular hyperplane and the original lifts are
exactly their translates by the two choices of sign on this unit.
-/

namespace FJ.Lattices.LongShadows.IntLattice

variable {n : Nat} (L : IntLattice n) {w t : IntVec n}

/-- Unit generators oriented by their positive component in `w`. -/
noncomputable def activeUnits (w : IntVec n) : List (IntVec n) :=
  (L.partsOf w).filter fun t => decide (L.normI t = 1)

/-- The residual class can be taken in the original lattice. -/
noncomputable def dropUnits (w : IntVec n) : IntVec n :=
  (L.activeUnits w).foldl subInt w

def unitNegCount (χ : SignChar n) (ts : List (IntVec n)) : Nat :=
  (ts.filter fun t => decide (χ.val t = -1)).length

theorem mem_activeUnits : t ∈ L.activeUnits w ↔ L.IsPart w t ∧ L.normI t = 1 := by
  simp only [activeUnits, List.mem_filter, L.mem_partsOf, decide_eq_true_eq]

theorem activeUnits_nodup (w : IntVec n) : (L.activeUnits w).Nodup :=
  (L.partsOf_nodup _).filter _

theorem activeUnits_orth {s : IntVec n} (hs : s ∈ L.activeUnits w)
    (ht : t ∈ L.activeUnits w) (hne : s ≠ t) : L.dotI s t = 0 := by
  obtain ⟨hp, hu⟩ := L.mem_activeUnits.mp hs
  obtain ⟨hq, hv⟩ := L.mem_activeUnits.mp ht
  apply L.unit_orth hu hv hne
  intro heq
  unfold IsPart at hp hq
  rw [hu, heq, L.dotI_neg_right] at hp
  omega

private theorem restore_part (w t : IntVec n) : addInt (subInt w t) t = w := by
  funext i
  simp [addInt, subInt]

theorem residual_shortest (hw : L.IsShortest w) (hp : L.IsPart w t) :
    L.IsShortest (subInt w t) :=
  L.partition_sub_shortest_left (by rw [restore_part]; exact hw)
    ((L.dotI_comm t _).symm.trans ((L.isPart_iff_orth w t).mp hp))

/-- Orthogonal substitution on the complement of an arbitrary part. -/
theorem residual_lift_orth (hw : L.IsShortest w) (hp : L.IsPart w t)
    {x : IntVec n} (hx : x ∈ L.shortestLifts (subInt w t)) : L.dotI x t = 0 := by
  have hs : L.IsShortest (addInt (subInt w t) t) := by rw [restore_part]; exact hw
  have horth : L.dotI (subInt w t) t = 0 := by
    rw [L.dotI_comm]; exact (L.isPart_iff_orth _ _).mp hp
  exact (L.partition_sub_orth hs horth hx (L.self_mem_shortestLifts t)).1

theorem residual_lifts (hw : L.IsShortest w) (hp : L.IsPart w t)
    {x : IntVec n} (hx : x ∈ L.shortestLifts (subInt w t)) :
    addInt x t ∈ L.shortestLifts w ∧ subInt x t ∈ L.shortestLifts w := by
  have hs : L.IsShortest (addInt (subInt w t) t) := by rw [restore_part]; exact hw
  have horth : L.dotI (subInt w t) t = 0 := by
    rw [L.dotI_comm]; exact (L.isPart_iff_orth _ _).mp hp
  have hneg : negInt t ∈ L.shortestLifts t :=
    L.mem_shortestLifts.mpr ⟨(SameMod2.refl t).neg, L.normI_neg _⟩
  have hplus := (L.partition_sub_orth hs horth hx (L.self_mem_shortestLifts t)).2
  have hminus := (L.partition_sub_orth hs horth hx hneg).2
  have hsub : addInt x (negInt t) = subInt x t := by
    funext i; simp [addInt, negInt, subInt]; omega
  rw [restore_part] at hplus hminus
  rw [hsub] at hminus
  exact ⟨hplus, hminus⟩

theorem residual_norm_unit (hp : L.IsPart w t) (ht : L.normI t = 1) :
    L.normI (subInt w t) + 1 = L.normI w := by
  unfold IsPart at hp
  rw [L.normI_sub]; omega

theorem residual_normNat_unit (hp : L.IsPart w t) (ht : L.normI t = 1) :
    L.normNat (subInt w t) + 1 = L.normNat w := by
  have := L.residual_norm_unit hp ht
  have := L.normI_nonneg (subInt w t)
  unfold normNat; omega

/-- Each shortest lift has unit component either `1` or `-1`. -/
theorem unit_lift_dot (hw : L.IsShortest w) (hp : L.IsPart w t) (ht : L.normI t = 1)
    {x : IntVec n} (hx : x ∈ L.shortestLifts w) : L.dotI x t = 1 ∨ L.dotI x t = -1 := by
  obtain ⟨hmod, hn⟩ := L.mem_shortestLifts.mp hx
  have hbound := (L.isShortest_iff_parts x).mp (IsShortest.of_sameMod2_eq_norm L hw hmod hn)
  have hlo := hbound (negInt t)
  have hhi := hbound t
  rw [L.dotI_neg_right, L.normI_neg] at hlo
  obtain ⟨p, rfl⟩ := hmod
  rw [L.dotI_sub_left, L.dotI_smul_left] at hlo hhi ⊢
  unfold IsPart at hp
  omega

theorem unit_lift_cases (hw : L.IsShortest w) (hp : L.IsPart w t) (ht : L.normI t = 1)
    {x : IntVec n} (hx : x ∈ L.shortestLifts w) :
    ∃ y ∈ L.shortestLifts (subInt w t), x = addInt y t ∨ x = subInt y t := by
  have hd := L.unit_lift_dot hw hp ht hx
  have hn := L.residual_norm_unit hp ht
  obtain ⟨⟨p, hx⟩, hnorm⟩ := L.mem_shortestLifts.mp hx
  rcases hd with hd | hd
  · refine ⟨subInt x t, L.mem_shortestLifts.mpr ⟨⟨p, ?_⟩, ?_⟩, Or.inl (restore_part _ _).symm⟩
    · rw [hx]; funext i; simp [subInt]; omega
    · rw [L.normI_sub]; omega
  · refine ⟨addInt x t, L.mem_shortestLifts.mpr ⟨⟨subInt p t, ?_⟩, ?_⟩, Or.inr ?_⟩
    · rw [hx]; funext i; simp [subInt, addInt, smulInt]; omega
    · rw [L.normI_add]; omega
    · funext i; simp [subInt, addInt]

/-- The factorization into the residual lifts and a two-point sign cube. -/
theorem shortestLifts_perm_unit (hw : L.IsShortest w) (hp : L.IsPart w t)
    (ht : L.normI t = 1) :
    (L.shortestLifts w).Perm
      (((L.shortestLifts (subInt w t)).map fun x => addInt x t) ++
       ((L.shortestLifts (subInt w t)).map fun x => subInt x t)) := by
  apply (List.perm_ext_iff_of_nodup (L.shortestLifts_nodup _) ?_).mpr
  · intro x
    rw [List.mem_append]
    constructor
    · intro hx
      obtain ⟨y, hy, rfl | rfl⟩ := L.unit_lift_cases hw hp ht hx
      · exact Or.inl (List.mem_map.mpr ⟨y, hy, rfl⟩)
      · exact Or.inr (List.mem_map.mpr ⟨y, hy, rfl⟩)
    · rintro (hx | hx)
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact (L.residual_lifts hw hp hy).1
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact (L.residual_lifts hw hp hy).2
  · apply List.nodup_append.mpr
    refine ⟨nodup_map_on (L.shortestLifts_nodup _) ?_,
      nodup_map_on (L.shortestLifts_nodup _) ?_, ?_⟩
    · intro x _ y _ h
      funext i
      have hi := congrFun h i
      simp only [addInt] at hi
      omega
    · intro x _ y _ h
      funext i
      have hi := congrFun h i
      simp only [subInt] at hi
      omega
    · intro u hu v hv heq
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hu
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hv
      have h := congrArg (fun z => L.dotI z t) heq
      rw [L.dotI_add_left, L.dotI_sub_left, L.residual_lift_orth hw hp hx,
        L.residual_lift_orth hw hp hy] at h
      change L.dotI t t = 1 at ht
      omega

/-- Reversing the unit component changes the twisted sign by `-χ(t)`. -/
theorem twistedSign_unit (hw : L.IsShortest w) (hp : L.IsPart w t) (ht : L.normI t = 1)
    (χ : SignChar n) {x : IntVec n} (hx : x ∈ L.shortestLifts (subInt w t)) :
    L.twistedSign χ w (addInt x t) = L.twistedSign χ (subInt w t) x ∧
    L.twistedSign χ w (subInt x t) = -L.twistedSign χ (subInt w t) x * (χ.val t : Rat) := by
  have hxt := L.residual_lift_orth hw hp hx
  obtain ⟨⟨p, hx⟩, _⟩ := L.mem_shortestLifts.mp hx
  have hpt : L.dotI p t = 0 := by
    rw [hx, L.dotI_sub_left, L.dotI_sub_left, L.dotI_smul_left] at hxt
    unfold IsPart at hp
    change L.dotI w t = L.dotI t t at hp
    omega
  have hnorm : L.normNat (addInt p t) = L.normNat p + 1 := by
    unfold normNat
    rw [L.normI_add, hpt, ht]
    have := L.normI_nonneg p
    omega
  have hplus : addInt x t = subInt w (smulInt 2 p) := by
    rw [hx]; funext i; simp [addInt, subInt]; omega
  have hminus : subInt x t = subInt w (smulInt 2 (addInt p t)) := by
    rw [hx]; funext i; simp [addInt, subInt, smulInt]; omega
  rw [hplus, hminus, hx, L.twistedSign_part, L.twistedSign_part, L.twistedSign_part,
    hnorm, Rat.pow_succ, χ.add, Rat.intCast_mul]
  exact ⟨rfl, by grind⟩

/-- Exact factorization of a twisted sum against any test function. -/
theorem twistedSum_unit (hw : L.IsShortest w) (hp : L.IsPart w t) (ht : L.normI t = 1)
    (χ : SignChar n) (f : IntVec n → Rat) :
    sumListRat ((L.shortestLifts w).map fun x => L.twistedSign χ w x * f x) =
    sumListRat ((L.shortestLifts (subInt w t)).map fun y =>
      L.twistedSign χ (subInt w t) y * (f (addInt y t) - (χ.val t : Rat) * f (subInt y t))) := by
  rw [sumListRat_perm ((L.shortestLifts_perm_unit hw hp ht).map _),
    List.map_append, sumListRat_append, List.map_map, List.map_map, ← sumListRat_map_add]
  apply sumListRat_map_congr
  intro y hy
  obtain ⟨hplus, hminus⟩ := L.twistedSign_unit hw hp ht χ hy
  simp only [Function.comp_apply, hplus, hminus]
  grind

/-- For ordinary signs this is the difference of the two faces. -/
theorem ordinarySum_unit (hw : L.IsShortest w) (hp : L.IsPart w t) (ht : L.normI t = 1)
    (f : IntVec n → Rat) :
    sumListRat ((L.shortestLifts w).map fun x => L.ordinarySign w x * f x) =
    sumListRat ((L.shortestLifts (subInt w t)).map fun y =>
      L.ordinarySign (subInt w t) y * (f (addInt y t) - f (subInt y t))) := by
  simpa [twistedSign, SignChar.trivial] using L.twistedSum_unit hw hp ht (SignChar.trivial n) f

end FJ.Lattices.LongShadows.IntLattice
