import FJ.Lattices.LongShadows.SupportGrouping
import FJ.Lattices.LongShadows.SupportCube
import FJ.Lattices.LongShadows.FacesPure

/-!
# Support bound from the constant term

Only the faces of exponent zero and nonzero mass contribute. Their half differences
are in bijection with the ternary relations. The common mass of a full sign pattern
is nonzero, so nonvanishing of the relation sum suffices for the support inequality.
-/

namespace FJ.Lattices.LongShadows.IntLattice.LeadingList

open Classical

variable {n m : Nat} {L : IntLattice n} {a b w : IntVec n}
    (T : L.LeadingList a b w m) (ξ : SignChar n) (J : Fin m → Bool)

theorem pairCoeff_negative (j : Int) (hj : j < 0) : T.pairCoeff ξ J j = 0 := by
  rw [T.pairCoeff_faces]
  apply sumListRat_map_zero
  intro z _
  split
  · next he =>
    have hm : T.faceMass z = 0 := by
      apply Classical.byContradiction
      intro hne
      unfold faceExp at he
      exact hne (T.faceMass_negative (T.face_nonempty hne) (by omega))
    rw [hm, Rat.zero_mul]
  · rfl

private noncomputable def activeFaces : List (IntVec n) :=
  (L.ballList (L.normNat w)).filter fun z => decide (0 = T.faceExp z ∧ T.faceMass z ≠ 0)

private theorem pairCoeff_active :
    T.pairCoeff ξ J 0 =
      sumListRat (T.activeFaces.map fun z => T.faceMass z * T.faceFactor ξ J z) := by
  rw [T.pairCoeff_faces, activeFaces]
  generalize L.ballList (L.normNat w) = I
  induction I with
  | nil => rfl
  | cons z I ih =>
    rw [List.map_cons, sumListRat_cons, ih, List.filter_cons]
    by_cases hz : 0 = T.faceExp z <;> by_cases he : T.faceMass z = 0 <;>
      simp [hz, he, Rat.zero_add]

private theorem activeFaces_relation {z : IntVec n} (hz : z ∈ T.activeFaces) :
    (T.H (T.h z) ∧ IsTernary (T.h z)) ∧ T.lift (T.h z) = z := by
  rw [activeFaces, List.mem_filter, decide_eq_true_eq] at hz
  obtain ⟨_, he, hne⟩ := hz
  have hx := T.face_nonempty hne
  unfold faceExp at he
  obtain ⟨hr, hl⟩ := T.faceMass_pure hx (by omega) hne
  exact ⟨⟨hr, T.h_ternary hx⟩, hl.symm⟩

private theorem lift_mem_activeFaces {v : IntVec m} (hv : T.H v) (ht : IsTernary v) :
    T.lift v ∈ T.activeFaces := by
  rw [activeFaces, List.mem_filter, L.mem_ballList, decide_eq_true_eq]
  have hσ := (L.sigma_parity T.hw).2
  have := T.length_eq
  have := ternarySupport_le v
  have hn := T.lift_norm hv ht
  have := L.normNat_cast (T.lift v)
  refine ⟨by omega, ?_, T.faceMass_ne_zero hv ht⟩
  rw [faceExp, T.h_lift hv, hn]
  omega

variable (R : List (IntVec m)) (hR : R.Nodup)
    (hRmem : ∀ h, h ∈ R ↔ T.H h ∧ IsTernary h)

include hR hRmem in
/-- The constant term, factored into the signed mass per full pattern and
the finite sum over ternary relations. -/
theorem pairCoeff_zero :
    T.pairCoeff ξ J 0 = T.A * sumListRat (R.map fun h =>
      (2 : Rat) ^ (m - ternarySupport h) * (ξ.val (T.lift h) : Rat) *
        (-1 : Rat) ^ ((List.finRange m).filter fun i => J i && h i != 0).length) := by
  rw [T.pairCoeff_active, ← sumListRat_map_mul_left]
  symm
  have hF : T.activeFaces.Nodup := (L.ballList_nodup _).filter _
  apply sumListRat_map_bij R T.activeFaces hR hF T.lift T.h
  · intro v hv
    obtain ⟨hh, ht⟩ := (hRmem v).mp hv
    exact T.lift_mem_activeFaces hh ht
  · intro z hz
    exact (hRmem _).mpr (T.activeFaces_relation hz).1
  · intro v hv
    exact T.h_lift ((hRmem v).mp hv).1
  · intro z hz
    exact (T.activeFaces_relation hz).2
  · intro v hv
    obtain ⟨hh, ht⟩ := (hRmem v).mp hv
    obtain ⟨hl, hn, hm⟩ := T.faceMass_ternary hh ht
    have he : T.faceExp (T.lift v) = 0 := by rw [faceExp, hl, hn]; omega
    rw [faceFactor, he, show PairLaurent.parity 0 = 1 by decide, hl, hm]
    grind

include hR hRmem in
/-- Section 4.4. Any chosen set with nonzero relation sum supplies the
corresponding lower bound for the twisted deficit. -/
theorem support_of_sum_ne_zero
    (hne : sumListRat (R.map fun h =>
      (2 : Rat) ^ (m - ternarySupport h) * (ξ.val (T.lift h) : Rat) *
        (-1 : Rat) ^ ((List.finRange m).filter fun i => J i && h i != 0).length) ≠ 0) :
    L.loss w + ((List.finRange m).filter J).length ≤ L.twistedDeficit ξ w := by
  apply T.support_of_coeff_ne_zero ξ J (T.pairCoeff_negative ξ J)
  rw [T.pairCoeff_zero ξ J R hR hRmem]
  intro h
  exact hne ((Rat.mul_eq_zero.mp h).resolve_left T.A_ne_zero)

/-- Binary-cube form, used when the character argument proves nonvanishing
by a sum of squares. -/
theorem support_of_cube_sum_ne_zero
    (hne : sumListInt ((allBools m).map fun x => sumListInt ((allBools m).map fun y =>
      if T.H (subInt (bitVec x) (bitVec y)) then
        bitSign J x * bitSign J y * ξ.val (T.lift (subInt (bitVec x) (bitVec y)))
      else 0)) ≠ 0) :
    L.loss w + ((List.finRange m).filter J).length ≤ L.twistedDeficit ξ w := by
  obtain ⟨R, hR, hRmem⟩ := T.exists_ternary_list
  apply T.support_of_sum_ne_zero ξ J R hR hRmem
  rw [T.cube_sum_eq ξ J R hR hRmem]
  exact rat_intCast_ne_zero hne

end FJ.Lattices.LongShadows.IntLattice.LeadingList
