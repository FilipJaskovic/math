import FJ.Lattices.LongShadows.UnitsOrder
import FJ.Lattices.LongShadows.LayerRestriction

/-!
# Removing the active unit lines

We may remove the unit parts in any order. The same list can be removed
from a class and from its orthogonal sum with an external part. Thus the
two twisted deficits decrease by exactly the same number.
-/

namespace FJ.Lattices.LongShadows.IntLattice

variable {n : Nat} (L : IntLattice n) {a w t : IntVec n}

theorem shortest_sub_unit (hs : L.IsShortest (addInt a w)) (h : L.dotI a w = 0)
    (hp : L.IsPart w t) : L.IsShortest (addInt a (subInt w t)) :=
  L.restrict_shortest hs h (L.isPart_complement hp)

theorem external_unit (ha : L.ExternalFor a w) (hp : L.IsPart w t) (_ht : L.normI t = 1) :
    L.ExternalFor a (subInt w t) :=
  ha.of_part (L.isPart_complement hp)

private theorem lift_residual_part (hw : L.IsShortest w) (hp : L.IsPart w t)
    {s : IntVec n} (hs : L.IsPart (subInt w t) s) : L.IsPart w s := by
  have he : addInt t (subInt w t) = w := by funext i; simp [addInt, subInt]; omega
  have hsum : L.IsShortest (addInt t (subInt w t)) := he.symm ▸ hw
  have hpart := L.part_lift_right hsum ((L.isPart_iff_orth _ _).mp hp) hs
  rw [he] at hpart
  exact hpart

/-- Subtracting a unit deletes just that unit from the active list, up to order. -/
theorem activeUnits_sub (hw : L.IsShortest w) (hp : L.IsPart w t) (ht : L.normI t = 1)
    {s : IntVec n} :
    s ∈ L.activeUnits (subInt w t) ↔ s ∈ L.activeUnits w ∧ s ≠ t := by
  constructor
  · intro hs
    obtain ⟨hq, hu⟩ := L.mem_activeUnits.mp hs
    refine ⟨L.mem_activeUnits.mpr ⟨L.lift_residual_part hw hp hq, hu⟩, ?_⟩
    rintro rfl
    unfold IsPart at hp hq
    rw [L.dotI_sub_left, hp] at hq
    change L.dotI s s - L.dotI s s = L.dotI s s at hq
    change L.dotI s s = 1 at ht
    omega
  · rintro ⟨hs, hne⟩
    have horth := L.activeUnits_orth (L.mem_activeUnits.mpr ⟨hp, ht⟩) hs (Ne.symm hne)
    obtain ⟨hq, hu⟩ := L.mem_activeUnits.mp hs
    refine L.mem_activeUnits.mpr ⟨?_, hu⟩
    unfold IsPart
    rw [L.dotI_sub_left, horth, Int.sub_zero]
    exact hq

/-- Induction along a complete list of active units, retaining the chosen order. -/
theorem activeUnits_induction (C : IntVec n → List (IntVec n) → Prop) (hw : L.IsShortest w)
    (base : ∀ u, L.IsShortest u → L.NoUnitPart u → C u [])
    (step : ∀ u t ts, L.IsShortest u → L.IsPart u t → L.normI t = 1 → t ∉ ts →
      ts.Perm (L.activeUnits (subInt u t)) → C (subInt u t) ts → C u (t :: ts)) :
    C w (L.activeUnits w) := by
  suffices ∀ (ts : List (IntVec n)) u, L.IsShortest u → ts.Perm (L.activeUnits u) → C u ts from
    this _ w hw (List.Perm.refl _)
  intro ts
  induction ts with
  | nil =>
    intro u hu hperm
    apply base u hu
    intro t hp ht
    have : t ∈ ([] : List (IntVec n)) := hperm.mem_iff.mpr (L.mem_activeUnits.mpr ⟨hp, ht⟩)
    cases this
  | cons t ts ih =>
    intro u hu hperm
    obtain ⟨hp, ht⟩ := L.mem_activeUnits.mp (hperm.mem_iff.mp List.mem_cons_self)
    obtain ⟨hne, hn⟩ := List.nodup_cons.mp (hperm.nodup_iff.mpr (L.activeUnits_nodup _))
    have htail : ts.Perm (L.activeUnits (subInt u t)) := by
      apply (List.perm_ext_iff_of_nodup hn (L.activeUnits_nodup _)).mpr
      intro s
      rw [L.activeUnits_sub hu hp ht, ← hperm.mem_iff, List.mem_cons]
      constructor
      · intro hs
        exact ⟨Or.inr hs, fun h => hne (h ▸ hs)⟩
      · intro h
        exact h.1.resolve_left h.2
    exact step u t ts hu hp ht hne htail (ih _ (L.residual_shortest hu hp) htail)

theorem unitNegCount_cons (χ : SignChar n) (t : IntVec n) (ts : List (IntVec n)) :
    unitNegCount χ (t :: ts) =
      unitNegCount χ ts + (if χ.val t = -1 then 1 else 0) := by
  by_cases ht : χ.val t = -1 <;> simp [unitNegCount, ht]

theorem unitNegCount_flip (χ ψ : SignChar n) (ts : List (IntVec n))
    (h : ∀ t ∈ ts, ψ.val t = -χ.val t) :
    unitNegCount χ ts + unitNegCount ψ ts = ts.length := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have he := h t List.mem_cons_self
    have hi := ih (fun s hs => h s (List.mem_cons_of_mem _ hs))
    rw [unitNegCount_cons, unitNegCount_cons, he, List.length_cons]
    rcases χ.pm t with ht | ht <;> rw [ht] <;> simp <;> omega

/-- Exact accounting after subtracting any sublist of the active units. -/
structure UnitRemoval (w : IntVec n) (ts : List (IntVec n)) : Prop where
  shortest : L.IsShortest (ts.foldl subInt w)
  part : L.IsPart w (ts.foldl subInt w)
  remaining : ∀ s, s ∈ L.activeUnits (ts.foldl subInt w) ↔ s ∈ L.activeUnits w ∧ s ∉ ts
  norm : L.normNat (ts.foldl subInt w) + ts.length = L.normNat w
  loss : L.loss (ts.foldl subInt w) = L.loss w
  deficit : ∀ χ, L.twistedDeficit χ w =
    L.twistedDeficit χ (ts.foldl subInt w) + unitNegCount χ ts

theorem remove_units (hw : L.IsShortest w) {ts : List (IntVec n)} (hn : ts.Nodup)
    (hs : ∀ t ∈ ts, t ∈ L.activeUnits w) : L.UnitRemoval w ts := by
  induction ts generalizing w with
  | nil =>
    refine ⟨hw, rfl, fun _ => ?_, rfl, rfl, fun _ => rfl⟩
    simp
  | cons t ts ih =>
    obtain ⟨hne, hn⟩ := List.nodup_cons.mp hn
    obtain ⟨hp, ht⟩ := L.mem_activeUnits.mp (hs t List.mem_cons_self)
    have hrest := ih (L.residual_shortest hw hp) hn (by
      intro s hm
      exact (L.activeUnits_sub hw hp ht).mpr
        ⟨hs s (List.mem_cons_of_mem _ hm), fun h => hne (h ▸ hm)⟩)
    refine ⟨hrest.shortest, L.lift_residual_part hw hp hrest.part, ?_, ?_,
      hrest.loss.trans (L.loss_unit hw hp ht).symm, ?_⟩
    · intro s
      rw [List.foldl_cons, hrest.remaining, L.activeUnits_sub hw hp ht, List.mem_cons]
      grind
    · rw [List.foldl_cons, List.length_cons]
      have := hrest.norm
      have := L.residual_normNat_unit hp ht
      omega
    · intro χ
      rw [List.foldl_cons, L.twistedDeficit_unit hw hp ht, hrest.deficit, unitNegCount_cons,
        Nat.add_assoc]

theorem remove_activeUnits (hw : L.IsShortest w) : L.UnitRemoval w (L.activeUnits w) :=
  L.remove_units hw (L.activeUnits_nodup _) (fun _ h => h)

theorem dropUnits_shortest (hw : L.IsShortest w) : L.IsShortest (L.dropUnits w) :=
  (L.remove_activeUnits hw).shortest

theorem dropUnits_isPart (hw : L.IsShortest w) : L.IsPart w (L.dropUnits w) :=
  (L.remove_activeUnits hw).part

theorem dropUnits_noUnit (hw : L.IsShortest w) : L.NoUnitPart (L.dropUnits w) := by
  intro t hp ht
  have hm := ((L.remove_activeUnits hw).remaining t).mp (L.mem_activeUnits.mpr ⟨hp, ht⟩)
  exact hm.2 hm.1

theorem dropUnits_norm (hw : L.IsShortest w) :
    L.normNat (L.dropUnits w) + (L.activeUnits w).length = L.normNat w :=
  (L.remove_activeUnits hw).norm

theorem dropUnits_loss (hw : L.IsShortest w) : L.loss (L.dropUnits w) = L.loss w :=
  (L.remove_activeUnits hw).loss

theorem dropUnits_sigma (hw : L.IsShortest w) :
    L.sigma (L.dropUnits w) + (L.activeUnits w).length = L.sigma w := by
  have := (L.sigma_parity hw).2
  have := (L.sigma_parity (L.dropUnits_shortest hw)).2
  have := L.dropUnits_loss hw
  have := L.dropUnits_norm hw
  omega

theorem dropUnits_deficit (hw : L.IsShortest w) (χ : SignChar n) :
    L.twistedDeficit χ w =
      L.twistedDeficit χ (L.dropUnits w) + unitNegCount χ (L.activeUnits w) :=
  (L.remove_activeUnits hw).deficit χ

theorem dropUnits_twistedOrder (hw : L.IsShortest w) (χ : SignChar n) :
    L.twistedOrder χ (L.dropUnits w) + (L.activeUnits w).length =
      L.twistedOrder χ w + unitNegCount χ (L.activeUnits w) := by
  have he := L.dropUnits_deficit hw χ
  have := L.dropUnits_norm hw
  have := L.twistedOrder_le_norm hw χ
  have := L.twistedOrder_le_norm (L.dropUnits_shortest hw) χ
  unfold twistedDeficit at he
  omega

private theorem foldl_sub_add (a w : IntVec n) (ts : List (IntVec n)) :
    ts.foldl subInt (addInt a w) = addInt a (ts.foldl subInt w) := by
  induction ts generalizing w with
  | nil => rfl
  | cons t ts ih =>
    have he : subInt (addInt a w) t = addInt a (subInt w t) := by
      funext i; simp only [addInt, subInt]; omega
    rw [List.foldl_cons, List.foldl_cons, he, ih]

/-- The active units of `w` also occur in the larger class, regardless of
whether that class contains other units. -/
theorem dropUnits_deficit_add (hs : L.IsShortest (addInt a w)) (h : L.dotI a w = 0)
    (χ : SignChar n) :
    L.twistedDeficit χ (addInt a w) =
      L.twistedDeficit χ (addInt a (L.dropUnits w)) + unitNegCount χ (L.activeUnits w) := by
  have hsub : ∀ t ∈ L.activeUnits w, t ∈ L.activeUnits (addInt a w) := by
    intro t ht
    obtain ⟨hp, hu⟩ := L.mem_activeUnits.mp ht
    exact L.mem_activeUnits.mpr ⟨L.part_lift_right hs h hp, hu⟩
  have he := (L.remove_units hs (L.activeUnits_nodup w) hsub).deficit χ
  rw [foldl_sub_add] at he
  exact he

/-- Add independent choices of the two signs on each unit generator. -/
def unitCubeLifts (ts ys : List (IntVec n)) : List (IntVec n) :=
  ts.foldr (fun t xs => (xs.map fun x => addInt x t) ++ (xs.map fun x => subInt x t)) ys

theorem unitCubeLifts_length (ts ys : List (IntVec n)) :
    (unitCubeLifts ts ys).length = 2 ^ ts.length * ys.length := by
  induction ts with
  | nil => simp [unitCubeLifts]
  | cons t ts ih =>
    unfold unitCubeLifts at *
    rw [List.foldr_cons, List.length_append, List.length_map, List.length_map, ih,
      List.length_cons, Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_assoc, Nat.two_mul]

/-- Every residual lift occurs once for each assignment of signs to the removed units. -/
theorem dropUnits_lifts (hw : L.IsShortest w) :
    (L.shortestLifts w).Perm
      (unitCubeLifts (L.activeUnits w) (L.shortestLifts (L.dropUnits w))) := by
  apply L.activeUnits_induction (fun u ts =>
    (L.shortestLifts u).Perm (unitCubeLifts ts (L.shortestLifts (ts.foldl subInt u)))) hw
  · intro u _ _
    exact List.Perm.refl _
  · intro u t ts hu hp ht _ _ ih
    exact (L.shortestLifts_perm_unit hu hp ht).trans
      ((ih.map (fun x => addInt x t)).append (ih.map (fun x => subInt x t)))

theorem dropUnits_lift_count (hw : L.IsShortest w) :
    (L.shortestLifts w).length =
      2 ^ (L.activeUnits w).length * (L.shortestLifts (L.dropUnits w)).length := by
  rw [(L.dropUnits_lifts hw).length_eq, unitCubeLifts_length]

/-- Successively combine the two faces on every removed unit. -/
def unitCubeTest (χ : SignChar n) (ts : List (IntVec n)) (f : IntVec n → Rat) : IntVec n → Rat :=
  ts.foldl (fun g t => fun x => g (addInt x t) - (χ.val t : Rat) * g (subInt x t)) f

theorem twistedSum_dropUnits (hw : L.IsShortest w) (χ : SignChar n) (f : IntVec n → Rat) :
    sumListRat ((L.shortestLifts w).map fun x => L.twistedSign χ w x * f x) =
    sumListRat ((L.shortestLifts (L.dropUnits w)).map fun y =>
      L.twistedSign χ (L.dropUnits w) y * unitCubeTest χ (L.activeUnits w) f y) := by
  refine L.activeUnits_induction (fun u ts => ∀ g,
    sumListRat ((L.shortestLifts u).map fun x => L.twistedSign χ u x * g x) =
    sumListRat ((L.shortestLifts (ts.foldl subInt u)).map fun y =>
      L.twistedSign χ (ts.foldl subInt u) y * unitCubeTest χ ts g y)) hw ?_ ?_ f
  · intro u _ _ g
    rfl
  · intro u t ts hu hp ht _ _ ih g
    exact (L.twistedSum_unit hu hp ht χ g).trans (ih _)

end FJ.Lattices.LongShadows.IntLattice
