import FJ.Lattices.LongShadows.PackingStep

/-!
# Composing successive orthogonal projections

The integral-coordinate condition in the original lattice is equivalent
to the successive conditions. We restore the last bit before invoking
the image condition for the earlier projection.
-/

namespace FJ.Lattices.LongShadows.IntLattice.LeadingList.Bulk

open Classical FJ.BinaryShadows Circuits

variable {m n : Nat} {L : IntLattice n} {a b w : IntVec n}
  {T : L.LeadingList a b w m} {P : List (Fin m)}

variable (D : Bulk T P) {i : Fin m} {j : Fin D.len}

theorem next_two (hi : i ∉ P) (h2 : Two T.H i) (hj : D.emb (D.S.f j) = T.f i) :
    Two D.S.H j := by
  apply D.s_ortho.H
  have hp : Perp T P (smulRat 2 (T.f i)) := by
    intro l hl
    have hn : i ≠ l := fun e => hi (e ▸ hl)
    rw [L.dotQ_smul_left, D.ortho, if_neg hn, Rat.mul_zero]
  have hl : BitLift T (smulRat 2 (T.f i)) (zero m) := by
    rw [← T.pivot_twice h2]
    exact lift_zero
  obtain ⟨y, hy⟩ := D.image _ hp _ (on_zero P) hl
  refine ⟨y, D.emb_inj ?_⟩
  rw [hy, D.S.F_smul, D.S.F_unit, D.emb_smul, hj]
  rfl

theorem no_unit (hc : Closed T.H P) : D.M.NoUnitPart D.W := by
  intro t hp ht
  obtain ⟨j, hj⟩ := D.S.unit_index hp ht
  obtain ⟨i, hi, he⟩ := D.source j
  obtain ⟨x, hx, z, hz⟩ := D.preimage t
  rw [← hj, he] at hz
  have h2 : T.H (smulInt 2 (bits x)) := by
    apply double_mem T.H_subgroup
    intro l hl
    exact D.two l (hx l (by cases h : x l <;> simp_all [bits]))
  apply hi
  apply hc i x hx
  have hrel : T.H (addInt (unitInt i) (bits x)) :=
    D.ortho.H ⟨z, by rw [T.F_add, T.F_unit, hz]⟩
  have hd : subInt (unitInt i) (bits x) =
      subInt (addInt (unitInt i) (bits x)) (smulInt 2 (bits x)) := by
    funext l
    simp only [subInt, addInt, smulInt]
    omega
  rw [hd]
  exact T.H_subgroup.sub_mem hrel h2

variable (E : Bulk D.S [j])

private theorem compose_preimage (hi : i ∉ P) (hj : D.emb (D.S.f j) = T.f i)
    (y : IntVec E.r) :
    ∃ x, On (i :: P) x ∧ BitLift T (D.emb (E.emb (ofInt y))) x := by
  obtain ⟨u, hu, t, ht⟩ := E.preimage y
  obtain ⟨v, hv, z, hz⟩ := D.preimage t
  obtain ⟨x, hx, he⟩ := insert_bit hi hv (bit_cases u j)
  refine ⟨x, hx, z, ?_⟩
  rw [hz, ht, F_single hu, D.emb_add, D.emb_smul, hj, he, T.F_add, T.F_smul, T.F_unit]
  funext l
  simp only [addRat]
  grind

private theorem compose_image (hi : i ∉ P) (hj : D.emb (D.S.f j) = T.f i)
    (u : RatVec n) (hu : Perp T (i :: P) u) (x : Word m) (hx : On (i :: P) x)
    (hl : BitLift T u x) : ∃ y, D.emb (E.emb (ofInt y)) = u := by
  obtain ⟨z, hz⟩ := hl
  obtain ⟨d, hd, he⟩ := extract_bit hx
  let c : Rat := (bits x i : Rat)
  let u' := addRat u (smulRat c (T.f i))
  have hp : Perp T P u' := by
    intro l hl
    have hn : i ≠ l := fun e => hi (e ▸ hl)
    rw [show u' = _ from rfl, L.dotQ_add_left, hu l (by simp [hl]),
      L.dotQ_smul_left, D.ortho, if_neg hn, Rat.mul_zero, Rat.add_zero]
  have hbit : BitLift T u' d := by
    refine ⟨z, ?_⟩
    rw [hz, he, T.F_add, T.F_smul, T.F_unit]
    funext l
    simp only [u', c, addRat]
    grind
  obtain ⟨t, ht⟩ := D.image u' hp d hd hbit
  let v := subRat (ofInt t) (smulRat c (D.S.f j))
  have hv : D.emb v = u := by
    unfold v
    rw [D.emb_sub, ht, D.emb_smul, hj]
    funext l
    simp only [u', addRat, subRat]
    grind
  have hvp : Perp D.S [j] v := by
    intro k hk
    obtain rfl := List.mem_singleton.mp hk
    rw [← D.emb_dot, hv, hj, hu i (by simp)]
  obtain ⟨r, hr, hf⟩ := single_bit (T := D.S) j (bit_cases x i)
  have hl' : BitLift D.S v r := by
    refine ⟨t, ?_⟩
    rw [hf]
    funext l
    simp only [v, c, addRat, subRat]
    grind
  obtain ⟨y, hy⟩ := E.image v hvp r hr hl'
  exact ⟨y, by rw [hy, hv]⟩

private theorem compose_removed (hi : i ∉ P) (hj : D.emb (D.S.f j) = T.f i)
    (l : Fin m) (hl : l ∈ i :: P) :
    (∀ y, L.dotQ (D.emb (E.emb y)) (T.f l) = 0) ∨ ∃ t, D.emb (E.emb (ofInt t)) = T.f l := by
  rcases List.mem_cons.mp hl with rfl | hl
  · rcases E.removed j (by simp) with h | ⟨t, ht⟩
    · exact Or.inl (fun y => by rw [← hj, D.emb_dot, h])
    · exact Or.inr ⟨t, by rw [ht, hj]⟩
  · rcases D.removed l hl with h | ⟨t, ht⟩
    · exact Or.inl (fun y => h _)
    · have hp : Perp D.S [j] (ofInt t) := by
        intro k hk
        obtain rfl := List.mem_singleton.mp hk
        have hn : l ≠ i := fun e => hi (e ▸ hl)
        rw [← D.emb_dot, ht, hj, D.ortho, if_neg hn]
      obtain ⟨s, hs⟩ := E.image _ hp _ (on_zero _) lift_zero
      exact Or.inr ⟨s, by rw [hs, ht]⟩

include E in
theorem cons (hi : i ∉ P) (h2 : Two T.H i) (hj : D.emb (D.S.f j) = T.f i) :
    Nonempty (Bulk T (i :: P)) := by
  refine ⟨{
    ortho := D.ortho, nodup := List.nodup_cons.mpr ⟨hi, D.nodup⟩
    two := ?_
    r := E.r, M := E.M, emb := fun u => D.emb (E.emb u)
    emb_add := fun x y => by rw [E.emb_add, D.emb_add]
    emb_smul := fun c y => by rw [E.emb_smul, D.emb_smul]
    emb_dot := fun x y => by rw [D.emb_dot, E.emb_dot]
    A := E.A, B := E.B, W := E.W
    emb_A := by rw [E.emb_A, D.emb_A]
    emb_B := by rw [E.emb_B, D.emb_B]
    emb_W := ?_, norm := ?_
    loss_b := E.loss_b.trans D.loss_b, loss_w := E.loss_w.trans D.loss_w
    len := E.len, S := E.S, s_ortho := E.s_ortho
    survive := ?_, source := ?_
    removed := D.compose_removed E hi hj
    preimage := D.compose_preimage E hi hj
    image := D.compose_image E hi hj }⟩
  · intro l hl
    rcases List.mem_cons.mp hl with rfl | hl
    · exact h2
    · exact D.two l hl
  · rw [bits_flag_cons hi, T.F_add, T.F_unit, ← D.emb_W, ← E.emb_W,
      F_flag_single, D.emb_add, hj]
    funext l
    simp only [addRat]
    grind
  · have hn := E.norm
    have hn' := D.norm
    simp only [List.length_cons, List.length_nil] at hn ⊢
    omega
  · intro l hl
    have hne : l ≠ i := fun h => hl (List.mem_cons.mpr (.inl h))
    obtain ⟨k, hk⟩ := D.survive l (fun h => hl (List.mem_cons.mpr (.inr h)))
    have hn : k ∉ [j] := by
      intro h
      obtain rfl := List.mem_singleton.mp h
      exact hne (D.ortho.inj (hk.symm.trans hj))
    obtain ⟨r, hr⟩ := E.survive k hn
    exact ⟨r, by rw [hr, hk]⟩
  · intro r
    obtain ⟨k, hk, hr⟩ := E.source r
    obtain ⟨l, hl, ht⟩ := D.source k
    refine ⟨l, ?_, by rw [hr, ht]⟩
    intro h
    rcases List.mem_cons.mp h with rfl | h
    · exact hk (List.mem_singleton.mpr (D.s_ortho.inj (D.emb_inj (ht.trans hj.symm))))
    · exact hl h

end FJ.Lattices.LongShadows.IntLattice.LeadingList.Bulk
