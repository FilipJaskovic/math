import FJ.Lattices.LongShadows.PackingBasic
import FJ.Lattices.LongShadows.AxisProject
import FJ.Lattices.LongShadows.AxisUnit
import FJ.Lattices.LongShadows.UnitsOrder

/-!
# Projection off a single position

If the axis is integral it is already a unit part. We leave its lattice
unchanged and subtract the unit from the reference lift. Otherwise the
projection of §5 provides the new lattice.
-/

namespace FJ.Lattices.LongShadows.IntLattice.LeadingList.Bulk

open Classical FJ.BinaryShadows Circuits

variable {m n : Nat} {L : IntLattice n} {a b w : IntVec n}
  {T : L.LeadingList a b w m} {P : List (Fin m)}

theorem on_nil {x : Word m} (hx : On [] x) : x = zero m :=
  funext fun _ => bit_false hx (List.not_mem_nil)

theorem lift_zero {z : IntVec n} : BitLift T (ofInt z) (zero m) := by
  refine ⟨z, ?_⟩
  rw [bits_zero, T.F_zero]
  funext j
  simp [addRat, zeroRat] <;> grind

theorem F_single {i : Fin m} {x : Word m} (hx : On [i] x) :
    T.F (bits x) = smulRat (bits x i : Rat) (T.f i) := by
  obtain ⟨y, hy, he⟩ := extract_bit hx
  rw [he, on_nil hy, bits_zero, T.F_add, T.F_zero, T.F_smul, T.F_unit]
  funext j
  simp [addRat, smulRat, zeroRat, addInt, smulInt, zeroInt, unitInt, Rat.zero_add]

theorem single_bit (i : Fin m) {l : Int} (hl : l = 0 ∨ l = 1) :
    ∃ x : Word m, On [i] x ∧ T.F (bits x) = smulRat (l : Rat) (T.f i) := by
  obtain ⟨x, hx, he⟩ := insert_bit (List.not_mem_nil (a := i)) (on_zero []) hl
  refine ⟨x, hx, ?_⟩
  rw [he, bits_zero, T.F_add, T.F_zero, T.F_smul, T.F_unit]
  funext j
  simp [addRat, zeroRat] <;> grind

theorem F_flag_single (T : L.LeadingList a b w m) (i : Fin m) :
    T.F (bits (flag [i])) = T.f i := by
  rw [F_single (flag_on [i])]
  funext j
  simp [flag, bits, smulRat]

theorem empty (ho : Ortho T) : Nonempty (Bulk T []) := by
  refine ⟨{
    ortho := ho, nodup := List.nodup_nil, two := by simp
    r := n, M := L, emb := id
    emb_add := fun _ _ => rfl, emb_smul := fun _ _ => rfl, emb_dot := fun _ _ => rfl
    A := a, B := b, W := w, emb_A := rfl, emb_B := rfl
    emb_W := ?_, norm := rfl, loss_b := rfl, loss_w := rfl
    len := m, S := T, s_ortho := ho
    survive := fun i _ => ⟨i, rfl⟩, source := fun i => ⟨i, by simp, rfl⟩
    removed := by simp
    preimage := fun _ => ⟨_, on_zero _, lift_zero⟩
    image := ?_ }⟩
  · rw [on_nil (flag_on []), bits_zero, T.F_zero]
    funext j
    simp [addRat, zeroRat] <;> grind
  · rintro u _ x hx ⟨z, hz⟩
    refine ⟨z, ?_⟩
    rw [on_nil hx, bits_zero, T.F_zero] at hz
    change ofInt z = _
    rw [hz]
    funext j
    simp [addRat, zeroRat] <;> grind

section OnePosition

variable {T : L.LeadingList a b w (m + 1)} {i : Fin (m+1)}
  {s : Nat} {M : IntLattice s} {A B W : IntVec s} {S : M.LeadingList A B W m}

private theorem remaining {e : RatVec s → RatVec n}
    (ho : Ortho T) (hd : ∀ u v, L.dotQ (e u) (e v) = M.dotQ u v)
    (hk : ∀ j, e (S.f j) = T.f (finSuccAbove i j)) :
    Ortho S ∧ (∀ l, l ∉ [i] → ∃ j, e (S.f j) = T.f l) ∧
      ∀ j, ∃ l, l ∉ [i] ∧ e (S.f j) = T.f l := by
  refine ⟨?_, ?_, fun j => ⟨_, by simpa using finSuccAbove_ne i j, hk j⟩⟩
  · intro j k
    rw [← hd, hk, hk, ho]
    by_cases h : j = k
    · simp [h]
    · have h' : finSuccAbove i j ≠ finSuccAbove i k := fun he => h (finSuccAbove_inj i he)
      simp [h, h']
  · intro l hl
    obtain ⟨j, rfl⟩ := axis_skip_surj (i := i) (j := l) (by simpa using hl)
    exact ⟨j, hk j⟩

theorem single_unit (ho : Ortho T) (h2 : Two T.H i) {t : IntVec n} (ht : ofInt t = T.f i) :
    Nonempty (Bulk T [i]) := by
  have ht1 : L.normI t = 1 := by
    apply Rat.intCast_inj.mp
    rw [← L.dotQ_ofInt, ht, T.pivot_unit h2]
    rfl
  have hp : L.IsPart w t := by
    unfold IsPart
    rw [ht1, L.dotI_comm]
    apply Rat.intCast_inj.mp
    rw [← L.dotQ_ofInt, ht, T.f_dot_w]
    rfl
  obtain ⟨S, hs⟩ := T.erase_unit i hp ht1 ht.symm
  obtain ⟨ho', hs', hi'⟩ := remaining (e := id) (S := S) ho (fun _ _ => rfl) hs
  refine ⟨{
    ortho := ho, nodup := by simp
    two := by simpa using h2
    r := n, M := L, emb := id
    emb_add := fun _ _ => rfl, emb_smul := fun _ _ => rfl, emb_dot := fun _ _ => rfl
    A := a, B := b, W := subInt w t, emb_A := rfl, emb_B := rfl
    emb_W := ?_, norm := L.residual_normNat_unit hp ht1, loss_b := rfl
    loss_w := (L.loss_unit T.hw hp ht1).symm
    len := m, S := S, s_ortho := ho', survive := hs', source := hi'
    removed := ?_, preimage := fun _ => ⟨_, on_zero _, lift_zero⟩
    image := ?_ }⟩
  · rw [ofInt_sub, F_flag_single, ← ht]
    funext j
    simp only [id, addRat, subRat]
    grind
  · intro j hj
    obtain rfl := List.mem_singleton.mp hj
    exact Or.inr ⟨t, ht⟩
  · rintro u _ x hx ⟨z, hz⟩
    refine ⟨subInt z (smulInt (bits x i) t), ?_⟩
    change ofInt _ = _
    rw [ofInt_sub, ofInt_smul, ht, hz, F_single hx]
    funext j
    simp only [addRat, subRat]
    grind

theorem single_project (ho : Ortho T) (h2 : Two T.H i) {ξ : SignChar n}
    (E : L.ProjectStep a b w (T.f i) ξ) : Nonempty (Bulk T [i]) := by
  have hor : ∀ j, j ≠ i → L.dotQ (T.f j) (T.f i) = 0 :=
    fun j hj => (ho j i).trans (if_neg hj)
  obtain ⟨hw, S, hs⟩ := T.project_list i E hor
  have hk : ∀ j, E.emb (S.f j) = T.f (finSuccAbove i j) := by
    intro j
    rw [hs, E.emb_proj, hor _ (finSuccAbove_ne i j)]
    funext k
    simp [subRat, smulRat] <;> grind
  obtain ⟨ho', hs', hi'⟩ := remaining ho E.emb_dot hk
  refine ⟨{
    ortho := ho, nodup := by simp
    two := by simpa using h2
    r := E.r, M := E.M, emb := E.emb
    emb_add := E.emb_add, emb_smul := E.emb_smul, emb_dot := E.emb_dot
    A := E.A, B := E.B, W := E.W, emb_A := E.emb_A, emb_B := E.emb_B
    emb_W := ?_, norm := E.norm, loss_b := E.loss_b, loss_w := hw
    len := m, S := S, s_ortho := ho', survive := hs', source := hi'
    removed := ?_, preimage := ?_, image := ?_ }⟩
  · rw [E.emb_W, F_flag_single]
    funext j
    simp only [addRat, subRat]
    grind
  · intro j hj
    obtain rfl := List.mem_singleton.mp hj
    exact Or.inl E.emb_orth
  · intro y
    obtain ⟨x, hx, he⟩ := single_bit (T := T) i (E.bit y)
    exact ⟨x, hx, E.lift y, by rw [he, E.lift_spec]⟩
  · rintro u hu x hx ⟨z, hz⟩
    exact (E.image u).mpr ⟨hu i (by simp), z, bits x i, by rw [hz, F_single hx]⟩

end OnePosition

end FJ.Lattices.LongShadows.IntLattice.LeadingList.Bulk
