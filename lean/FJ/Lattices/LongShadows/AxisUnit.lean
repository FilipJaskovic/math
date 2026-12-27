import FJ.Lattices.LongShadows.AxisBasic
import FJ.Lattices.LongShadows.FacesUniform
import FJ.Lattices.LongShadows.UnitsDrop

/-!
# Unit factors of a leading list

The two lifts above each residual lift have opposite ordinary signs. Their
contributions cancel unless some factor sees the unit axis. Such a factor
is forced to equal the oriented unit, and is therefore unique.
-/
namespace FJ.Lattices.LongShadows.IntLattice

variable {n m : Nat} {L : IntLattice n} {a b w t : IntVec n}

/-- Removing a unit part does not change the projection of a vector
perpendicular to that part. -/
theorem projU_sub_unit (L : IntLattice n) (hw : L.IsShortest w)
    (hp : L.IsPart w t) (ht : L.normI t = 1) {u : RatVec n}
    (ho : L.dotQ u (ofInt t) = 0) : L.projU (subInt w t) u = L.projU w u := by
  have incl {y : RatVec n} (hy : L.U (subInt w t) y) : L.U w y := by
    refine hy _ (L.isSubspace_U w) ?_
    intro z hz
    have H := (L.isSubspace_U w).sub_mem
      (L.U_of_lift (L.residual_lifts hw hp hz).1) (L.U_of_part hp)
    rw [← ofInt_sub, show subInt (addInt z t) t = z from
      funext (fun j => by simp [subInt, addInt])] at H
    exact H
  have orth {y : RatVec n} (hy : L.U (subInt w t) y) : L.dotQ y (ofInt t) = 0 := by
    rw [L.dotQ_comm]
    refine L.dotQ_zero_on_U ?_ hy
    intro z hz
    rw [L.dotQ_ofInt, L.dotI_comm, L.residual_lift_orth hw hp hz]
    rfl
  apply L.U_ext_lifts (incl (L.projU_mem _ _)) (L.projU_mem _ _)
  intro x hx
  rw [L.projU_dot _ (L.U_of_lift hx)]
  obtain ⟨y, hy, rfl | rfl⟩ := L.unit_lift_cases hw hp ht hx
  · rw [ofInt_add, L.dotQ_add_right, L.dotQ_add_right, L.projU_dot _ (L.U_of_lift hy),
      orth (L.projU_mem _ _), ho]
  · rw [ofInt_sub, L.dotQ_sub_right, L.dotQ_sub_right, L.projU_dot _ (L.U_of_lift hy),
      orth (L.projU_mem _ _), ho]

theorem FirstLayer.sub_unit {p : IntVec n} (hf : L.FirstLayer a w p)
    (ho : L.dotQ (ofInt p) (ofInt t) = 0) : L.FirstLayer a (subInt w t) p := by
  rw [L.dotQ_ofInt] at ho
  have hz : L.dotI p t = 0 := Rat.intCast_inj.mp ho
  constructor
  · unfold IsPart
    rw [L.dotI_add_left, L.dotI_comm (subInt _ _), L.dotI_sub_right,
      hz, hf.norm, hf.2, Int.sub_zero]
  · rw [L.dotI_sub_right, hz, hf.2, Int.sub_zero]

namespace LeadingList

variable (T : L.LeadingList a b w m)

theorem unit_dichotomy (hp : L.IsPart w t) (ht : L.normI t = 1) (i : Fin m) :
    L.dotQ (T.f i) (ofInt t) = 0 ∨ T.f i = ofInt t := by
  by_cases he : L.dotQ (T.f i) (ofInt t) = 0
  · exact Or.inl he
  right
  have hd : L.dotQ (T.f i) (ofInt t) = 1 := by
    have hx := T.s_sign (L.mem_shortestLifts.mpr
      ⟨⟨t, rfl⟩, L.part_to_lift_iff.mp hp⟩) i
    rw [s, ofInt_sub, ofInt_smul, L.dotQ_sub_right, L.dotQ_smul_right, T.f_dot_w] at hx
    grind
  apply L.U_ext_lifts (T.f_mem i) (L.U_of_part hp)
  intro x hx
  obtain ⟨y, hy, hxy⟩ := L.unit_lift_cases T.hw hp ht hx
  obtain ⟨h₁, h₂⟩ := L.residual_lifts T.hw hp hy
  have hz : L.dotQ (T.f i) (ofInt y) = 0 := by
    have hplus := T.s_sign h₁ i
    have hminus := T.s_sign h₂ i
    rw [s, ofInt_add, L.dotQ_add_right, hd] at hplus
    rw [s, ofInt_sub, L.dotQ_sub_right, hd] at hminus
    grind
  have hty : L.dotQ (ofInt t) (ofInt y) = 0 := by
    rw [L.dotQ_ofInt, L.dotI_comm, L.residual_lift_orth T.hw hp hy]
    rfl
  have htt : L.dotQ (ofInt t) (ofInt t) = 1 := by
    change L.normQ (ofInt t) = 1
    rw [L.normQ_ofInt, ht]
    rfl
  rcases hxy with rfl | rfl
  · rw [ofInt_add, L.dotQ_add_right, L.dotQ_add_right, hd, htt, hz, hty]
  · rw [ofInt_sub, L.dotQ_sub_right, L.dotQ_sub_right, hd, htt, hz, hty]

/-- Every active unit occurs with its prescribed orientation in the list. -/
theorem unit_index (hp : L.IsPart w t) (ht : L.normI t = 1) :
    ∃ i, T.f i = ofInt t := by
  apply Classical.byContradiction
  intro hn
  have ho (i : Fin m) : L.dotQ (T.f i) (ofInt t) = 0 :=
    (T.unit_dichotomy hp ht i).resolve_right (fun he => hn ⟨i, he⟩)
  apply T.moment
  rw [L.ordinarySum_unit T.hw hp ht]
  apply sumListRat_map_zero
  intro x _
  have he : (fun i => L.dotQ (T.f i) (ofInt (addInt x t))) =
      (fun i => L.dotQ (T.f i) (ofInt (subInt x t))) := by
    funext i
    rw [ofInt_add, ofInt_sub, L.dotQ_add_right, L.dotQ_sub_right, ho]
    grind
  rw [he, Rat.sub_self, Rat.mul_zero]

theorem unit_perp (hp : L.IsPart w t) (ht : L.normI t = 1)
    {i : Fin m} (hi : T.f i = ofInt t) {j : Fin m} (hne : j ≠ i) :
    L.dotQ (T.f j) (ofInt t) = 0 :=
  (T.unit_dichotomy hp ht j).resolve_right (fun he => hne (T.f_inj (he.trans hi.symm)))

variable (T : L.LeadingList a b w (m+1))

theorem erase_unit_moment (i : Fin (m+1)) (hp : L.IsPart w t)
    (ht : L.normI t = 1) (hi : T.f i = ofInt t) :
    sumListRat ((L.shortestLifts (subInt w t)).map fun y =>
      L.ordinarySign (subInt w t) y *
        finProdRat (fun j => L.dotQ (T.f (finSuccAbove i j)) (ofInt y))) ≠ 0 := by
  intro hz
  apply T.moment
  rw [L.ordinarySum_unit T.hw hp ht]
  refine Eq.trans ?_ ((congrArg (fun z : Rat => 2 * z) hz).trans (Rat.mul_zero _))
  rw [← sumListRat_map_mul_left]
  apply sumListRat_map_congr
  intro y hy
  have hty : L.dotQ (ofInt t) (ofInt y) = 0 := by
    rw [L.dotQ_ofInt, L.dotI_comm, L.residual_lift_orth T.hw hp hy]
    rfl
  have htt : L.dotQ (ofInt t) (ofInt t) = 1 := by
    change L.normQ (ofInt t) = 1
    rw [L.normQ_ofInt, ht]
    rfl
  have ho (j : Fin m) := T.unit_perp hp ht hi (finSuccAbove_ne i j)
  have he₁ : (fun j => L.dotQ (T.f (finSuccAbove i j)) (ofInt (addInt y t))) =
      (fun j => L.dotQ (T.f (finSuccAbove i j)) (ofInt y)) := by
    funext j
    rw [ofInt_add, L.dotQ_add_right, ho, Rat.add_zero]
  have he₂ : (fun j => L.dotQ (T.f (finSuccAbove i j)) (ofInt (subInt y t))) =
      (fun j => L.dotQ (T.f (finSuccAbove i j)) (ofInt y)) := by
    funext j
    rw [ofInt_sub, L.dotQ_sub_right, ho]
    grind
  rw [axis_prod_skip i, axis_prod_skip i, he₁, he₂, hi, ofInt_add, ofInt_sub,
    L.dotQ_add_right, L.dotQ_sub_right, htt, hty]
  grind

/-- Deleting the unique factor on an active unit preserves the leading list. -/
theorem erase_unit (i : Fin (m+1)) (hp : L.IsPart w t) (ht : L.normI t = 1)
    (hi : T.f i = ofInt t) :
    ∃ S : L.LeadingList a b (subInt w t) m, ∀ j, S.f j = T.f (finSuccAbove i j) := by
  let k := finSuccAbove i
  have hp₀ (j : Fin m) : L.dotQ (ofInt (T.p (k j))) (ofInt t) = 0 := by
    rw [T.p_dot _ (L.U_of_part hp)]
    exact T.unit_perp hp ht hi (finSuccAbove_ne i j)
  have hq₀ (j : Fin m) : L.dotQ (ofInt (T.q (k j))) (ofInt t) = 0 := by
    rw [T.q_dot _ (L.U_of_part hp)]
    exact T.unit_perp hp ht hi (finSuccAbove_ne i j)
  have hab : L.dotI (addInt a b) w = 0 := by
    rw [L.dotI_add_left, T.ha.2.1, T.hb.2.1]
    rfl
  have hs : m = L.sigma (subInt w t) :=
    Nat.succ.inj (T.length_eq.trans (L.sigma_unit T.hw hp ht))
  refine ⟨⟨L.external_unit T.ha hp ht, L.external_unit T.hb hp ht, T.hab,
    L.shortest_sub_unit T.hshort hab hp, hs, T.p ∘ k, T.q ∘ k, T.f ∘ k,
    fun j => (T.p_first _).sub_unit (hp₀ j), fun j => (T.q_first _).sub_unit (hq₀ j),
    fun j => T.matched _, ?_, ?_, T.erase_unit_moment i hp ht hi⟩, fun _ => rfl⟩
  · intro j
    exact (L.projU_sub_unit T.hw hp ht (hp₀ j)).trans (T.p_proj _)
  · intro j
    exact (L.projU_sub_unit T.hw hp ht (hq₀ j)).trans (T.q_proj _)

end LeadingList
end FJ.Lattices.LongShadows.IntLattice
