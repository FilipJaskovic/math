import FJ.Lattices.LongShadows.FacesUniform

/-!
# Ternary relations give faces

Fixing a half difference fixes every sign in its support. Conversely the
coordinate conditions in the definition of the relation subgroup force all
lifts with those prescribed signs onto the desired face.
-/
namespace FJ.Lattices.LongShadows.IntLattice.LeadingList

open Classical

variable {n m : Nat} {L : IntLattice n} {a b w : IntVec n}
variable (T : L.LeadingList a b w m) {x z : IntVec n} {v : IntVec m}

/-- Subtracting twice a part of any lift produces another lift. -/
theorem lift_of_part (hx : x ∈ L.shortestLifts w) (hz : L.IsPart x z) :
    subInt x (smulInt 2 z) ∈ L.shortestLifts w := by
  obtain ⟨hs, hn⟩ := L.mem_shortestLifts.mp hx
  exact L.mem_shortestLifts.mpr ⟨hs.trans ⟨z, rfl⟩, (L.part_to_lift_iff.mp hz).trans hn⟩

/-- Each nonzero half difference of two signs must equal the first sign. -/
theorem sign_on_face (hx : x ∈ L.shortestLifts w) (hz : L.IsPart x z) (i : Fin m) :
    T.h z i = 0 ∨ T.h z i = L.dotI (T.p i) x := by
  have hx' := (T.p_first i).sign T.ha hx
  have hy' := (T.p_first i).sign T.ha (lift_of_part hx hz)
  rw [L.dotI_sub_right, L.dotI_smul_right] at hy'
  unfold h
  omega

theorem h_ternary (hz : ∃ x ∈ L.shortestLifts w, L.dotI x z = L.normI z) :
    IsTernary (T.h z) := by
  obtain ⟨x, hx, hp⟩ := hz
  intro i
  have := T.sign_on_face hx hp i
  have := (T.p_first i).sign T.ha hx
  omega

theorem matches_of_part (hx : x ∈ L.shortestLifts w) (hz : L.IsPart x z) :
    T.Matches (T.h z) x := by
  intro i hne
  rw [T.s_eq_dotI hx, (T.sign_on_face hx hz i).resolve_left hne]

private theorem ternary_squares (ht : IsTernary v) :
    sumFinRat (fun i => (v i : Rat) * (v i : Rat)) = (ternarySupport v : Rat) := by
  unfold sumFinRat ternarySupport
  generalize List.finRange m = I
  induction I with
  | nil => rfl
  | cons i I ih =>
    rw [List.map_cons, sumListRat_cons, ih, List.filter_cons]
    rcases ht.cases i with h | h | h <;> simp [h, Rat.natCast_add] <;> grind

/-- On a ternary relation the squared norm equals the number of specified signs. -/
theorem lift_norm (hv : T.H v) (ht : IsTernary v) :
    L.normNat (T.lift v) = ternarySupport v := by
  apply Rat.natCast_inj.mp
  rw [← ternary_squares ht, ← T.F_norm hv, ← T.lift_spec hv, L.normQ_ofInt, ← L.normNat_cast]
  rfl

theorem matches_iff_part (hv : T.H v) (hx : x ∈ L.shortestLifts w) :
    T.Matches v x ↔ L.IsPart x (T.lift v) := by
  constructor
  · intro hm
    have he : L.dotQ (ofInt (T.lift v)) (ofInt x) = L.normQ (ofInt (T.lift v)) := by
      rw [T.lift_spec hv, T.F_norm hv, T.F_dot]
      apply sumFinRat_congr
      intro i
      by_cases h : v i = 0
      · simp [h]
      · rw [show L.dotQ (T.f i) (ofInt x) = (v i : Rat) from hm i h]
    rw [L.dotQ_ofInt, L.dotI_comm, L.normQ_ofInt] at he
    exact Rat.intCast_inj.mp he
  · intro hz
    have hm := T.matches_of_part hx hz
    rw [T.h_lift hv] at hm
    exact hm

/-- Equation (mass). This direction uses only the defining equations of the subgroup. -/
theorem faceMass_ternary (hv : T.H v) (ht : IsTernary v) :
    T.h (T.lift v) = v ∧ L.normNat (T.lift v) = ternarySupport v ∧
    T.faceMass (T.lift v) = (2 : Rat) ^ (m - ternarySupport v) * T.A := by
  refine ⟨T.h_lift hv, T.lift_norm hv ht, Eq.trans ?_ (T.uniform_partial ht)⟩
  apply sumListRat_map_congr
  intro x hx
  exact ite_cond_congr (propext (T.matches_iff_part hv hx).symm)

theorem faceMass_ne_zero (hv : T.H v) (ht : IsTernary v) : T.faceMass (T.lift v) ≠ 0 := by
  rw [(T.faceMass_ternary hv ht).2.2]
  exact fun h => T.A_ne_zero ((Rat.mul_eq_zero.mp h).resolve_left (two_pow_ne_zero _))

theorem face_nonempty (hne : T.faceMass z ≠ 0) :
    ∃ x ∈ L.shortestLifts w, L.dotI x z = L.normI z := by
  apply Classical.byContradiction
  intro h
  exact hne (sumListRat_map_zero _ _ (fun x hx => if_neg (fun e => h ⟨x, hx, e⟩)))

end FJ.Lattices.LongShadows.IntLattice.LeadingList
