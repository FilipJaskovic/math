import FJ.Lattices.LongShadows.ModelAxes

/-!
# Embedding the block recovered in §11

Only the integral parts furnishing the two full eights and the three
coordinate-plane masks need be tested for characteristic parity.  Adding
the first two masks adjusts the last two bits of each plane mask.  The
sign-change lemma then identifies the entire lattice in the block span.
-/

namespace FJ.Lattices.LongShadows.IntLattice.Model

variable {n : Nat} {L : IntLattice n} {a : Fin 23 → RatVec n} {w : IntVec n}

private theorem parity_subgroup (h : Orth L a) :
    IsIntSubgroup (fun x => Present a x ∧ Parity x) := by
  have hs := present_subgroup a
  constructor
  · exact ⟨hs.zero_mem, parity_zero⟩
  · intro x y hx hy
    exact ⟨hs.add_mem hx.1 hy.1, parity_add hx.2 hy.2 (present_integral h _ _ hx.1 hy.1)⟩
  · intro x hx
    exact ⟨hs.neg_mem hx.1, parity_neg hx.2 (present_integral h _ _ hx.1 hx.1)⟩

private theorem mask_agree {x y : IntVec 23} (hx : Mask x) (hy : Mask y)
    (hp : ∀ i, x (pivot i) % 2 = y (pivot i) % 2) :
    ∀ j, x j % 2 = y j % 2 := by
  intro j
  rw [mask_formula hx, mask_formula hy]
  exact sum_mod_congr fun i => mul_mod_congr (hp i) rfl

private theorem adjust_pivots {i : Fin 5} (hi : i.val < 3)
    {t u z : IntVec 23} (ht : ∀ j : Fin 23, j.val < 7 → t j % 2 = row i j)
    (hu : ∀ j, u j % 2 = row 3 j % 2) (hz : ∀ j, z j % 2 = row 4 j % 2) :
    let x := addInt (addInt t (smulInt (t 7) u)) (smulInt (t 15) z)
    ∀ k, x (pivot k) % 2 = gen i (pivot k) % 2 := by
  intro x k
  have he (j) : x j % 2 = (t j + t 7 * row 3 j + t 15 * row 4 j) % 2 := by
    have := mul_mod_congr (a := t 7) rfl (hu j)
    have := mul_mod_congr (a := t 15) rfl (hz j)
    simp only [x, addInt, smulInt]
    omega
  rw [he, gen_mod]
  have hc : ∀ k : Fin 5, (pivot k).val < 7 ∨ k = 3 ∨ k = 4 := by decide
  rcases hc k with h | rfl | rfl
  · have hh : ∀ j : Fin 23, j.val < 7 → row 3 j = 0 ∧ row 4 j = 0 := by decide
    rw [(hh _ h).1, (hh _ h).2, Int.mul_zero, Int.mul_zero, Int.add_zero, Int.add_zero, ht _ h]
    have := ht _ h
    omega
  · rw [row_pivot, row_pivot, row_pivot, show pivot 3 = 7 by decide]
    have hne : (3 : Fin 5) ≠ i := by omega
    simp [unitInt, hne]
    omega
  · rw [row_pivot, row_pivot, row_pivot, show pivot 4 = 15 by decide]
    have hne : (4 : Fin 5) ≠ i := by omega
    simp [unitInt, hne]
    omega

private theorem Frame.eight_lift (h : Frame L w a) (i : Fin 5) (hi : 3 ≤ i.val) :
    ∃ t, Present a t ∧ Parity t ∧ ∀ j, t j % 2 = row i j % 2 := by
  obtain ⟨p, hp, hs, hm⟩ := h.eightMask i hi
  obtain ⟨t, ht, hc⟩ := axes_coordinates h.orth h.doubles hs
  refine ⟨t, ⟨p, ht⟩, ht.parity_part h.orth h.coord hp, ?_⟩
  intro j
  obtain ⟨r, hr, hrow⟩ := hm j
  have he := Rat.intCast_inj.mp ((hc j).trans hr)
  omega

theorem Frame.lifts (h : Frame L w a) :
    ∀ i, ∃ t, Present a t ∧ Parity t ∧ ∀ j, t j % 2 = row i j % 2 := by
  intro i
  by_cases hi : 3 ≤ i.val
  · exact h.eight_lift i hi
  obtain ⟨u, hu, pu, mu⟩ := h.eight_lift 3 (by decide)
  obtain ⟨z, hz, pz, mz⟩ := h.eight_lift 4 (by decide)
  obtain ⟨p, hp, hs, hm⟩ := h.planeMask i (by omega)
  obtain ⟨t, ht, hc⟩ := axes_coordinates h.orth h.doubles hs
  have mt (j : Fin 23) (hj : j.val < 7) : t j % 2 = row i j := by
    obtain ⟨r, hr, hrow⟩ := hm j hj
    rw [Rat.intCast_inj.mp ((hc j).trans hr), hrow]
  let x := addInt (addInt t (smulInt (t 7) u)) (smulInt (t 15) z)
  have het := ht.parity_part h.orth h.coord hp
  have hg := parity_subgroup h.orth
  have hx : Present a x ∧ Parity x :=
    hg.add_mem (hg.add_mem ⟨⟨p, ht⟩, het⟩ (hg.smul_mem (t 7) ⟨hu, pu⟩))
      (hg.smul_mem (t 15) ⟨hz, pz⟩)
  have hmask := present_mask h.orth h.present_kernel hx.1
  have he := mask_agree hmask (gen_mask i) (adjust_pivots (i := i) (by omega) mt mu mz)
  exact ⟨x, hx.1, hx.2, fun j => (he j).trans (gen_mod i j)⟩

/-- A signed copy of the model contained in the given span already
accounts for every integral vector there, by self-duality of the model. -/
theorem axes_embedding (ho : Orth L a) (hd : ∀ j, ∃ p, ofInt p = smulRat 2 (a j))
    (hk : ∀ y, Kernel y → Present a (smulInt 2 y))
    (hl : ∀ i, ∃ t, Present a t ∧ Parity t ∧ ∀ j, t j % 2 = row i j % 2) :
    ∃ f : IntVec 23 → IntVec n,
      (∀ x y, f (addInt x y) = addInt (f x) (f y)) ∧
      (∀ x y, L.dotI (f x) (f y) = O23.dotI x y) ∧
      (∀ x, InSpan a (ofInt (f x))) ∧ ofInt (f O23_W) = linCombRat (ofInt W) a ∧
      (∀ p, InSpan a (ofInt p) → ∃ x, f x = p) := by
  obtain ⟨s, hs, hh⟩ := signed_block_in (present_subgroup a) hk (present_integral ho) hl
  let f : IntVec 23 → IntVec n := fun x => Classical.choose (hh _ (loc_mem x))
  have hf (x) : Realizes a (flip s (loc x)) (f x) := Classical.choose_spec (hh _ (loc_mem x))
  refine ⟨f, ?_, ?_, fun x => (hf x).span, ?_, ?_⟩
  · intro x y
    have h := hf (addInt x y)
    rw [loc_add, flip_add] at h
    exact h.inj ((hf x).add (hf y))
  · intro x y
    have h := (hf x).dot (hf y) ho
    rw [flip_ip, O23_dot] at h
    omega
  · have h := hf O23_W
    rw [O23_W_loc, flip_smul, hs] at h
    exact (realizes_double _ _ _).mp h
  · intro p hp
    obtain ⟨t, ht, _⟩ := axes_coordinates ho hd hp
    have hb : Block (flip s t) := by
      apply (block_self_dual _).mpr
      intro u hu
      have hh' := present_integral ho _ _ (hh u hu) (show Present a t from ⟨p, ht⟩)
      rw [← flip_ip s u (flip s t), flip_invol]
      exact hh'
    obtain ⟨x, hx⟩ := (loc_iff _).mp hb
    have h := hf x
    rw [← hx, flip_invol] at h
    exact ⟨x, h.inj ht⟩

/-- The block of §11 carries the characteristic vector of §7, with the
sign changes fixing its two zero-index coordinates. -/
theorem Frame.embed (h : Frame L w a) :
    ∃ f : IntVec 23 → IntVec n,
      (∀ x y, f (addInt x y) = addInt (f x) (f y)) ∧
      (∀ x y, L.dotI (f x) (f y) = O23.dotI x y) ∧
      (∀ x, InSpan a (ofInt (f x))) ∧ ofInt (f O23_W) = linCombRat (ofInt W) a := by
  obtain ⟨f, h1, h2, h3, h4, _⟩ := axes_embedding h.orth h.doubles h.present_kernel h.lifts
  exact ⟨f, h1, h2, h3, h4⟩

end FJ.Lattices.LongShadows.IntLattice.Model
