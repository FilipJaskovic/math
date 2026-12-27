import FJ.Lattices.LongShadows.PackingAverage

/-!
# Exact twisted orders after projecting the whole leading list

The order on the selected planes is the number of negatives. A
nontrivial extension on another plane has strictly larger weight, hence
cannot contribute in that degree. The full moment therefore survives
for the extension trivial on all remaining planes.
-/

namespace FJ.Lattices.LongShadows.IntLattice.LeadingList.Bulk

open Classical FJ.BinaryShadows Circuits

variable {m n : Nat} {L : IntLattice n} {a b w : IntVec n}
  {T : L.LeadingList a b w m} {P : List (Fin m)}

variable {k : Nat} {c d : Word m}

theorem extend (hc : Functional T.H (List.finRange m) c)
    (hd : perp (subgroup T P) d) : Functional T.H (List.finRange m) (c ⊞ d) := by
  refine ⟨on_full _, ?_⟩
  intro x hx hr
  have he : subgroup T P x := ⟨x, _, ⟨hx, hr⟩, on_zero P, by simp⟩
  rw [dot_add, hc.2 _ hx hr, hd x he]
  rfl

theorem extend_strict (hc : On P c) (hd : perp (subgroup T P) d) (hne : d ≠ zero m) :
    weight c < weight (c ⊞ d) := by
  have h : Below c (c ⊞ d) := by
    intro i hi
    have hu : On P (unit i) := by
      intro j hj
      have := of_decide_eq_true hj
      exact this ▸ hc i hi
    have hm : subgroup T P (unit i) :=
      ⟨zero m, unit i, ⟨on_zero _, T.H_subgroup.zero_mem⟩, hu, by simp⟩
    have hz := hd _ hm
    rw [dot_comm, dot_unit] at hz
    simp [plus, hi, hz]
  have hw := h.weight_add
  rw [← plus_assoc, plus_self, zero_plus] at hw
  have := weight_pos_iff.mpr hne
  omega

variable (E : Bulk T (List.finRange m))

theorem full_lower (hB : L.loss b = L.loss w) (hn : L.normNat b = 2 * L.loss w)
    (U : Triangles T.H k) (hc : Functional T.H (List.finRange m) c) :
    weight c ≤ E.M.twistedOrder (E.twist hc) E.B :=
  E.b_order_ge hB hn hc (even_weights (full_relation U) _) (evens_length _)

theorem compare_orders (D : Bulk T P) (hB : L.loss b = L.loss w)
    (hn : L.normNat b = 2 * L.loss w) (U : Triangles T.H k)
    (hc : Functional T.H (List.finRange m) c) (hs : On P c)
    (hord : D.M.twistedOrder (D.twist (restrict_char hc hs)) D.B = weight c) :
    E.M.twistedOrder (E.twist hc) E.B = weight c := by
  have hl := E.full_lower hB hn U hc
  by_cases he : E.M.twistedOrder (E.twist hc) E.B = weight c
  · exact he
  obtain ⟨q, hq, hne⟩ := witness D.S.hb.left_shortest (D.twist (restrict_char hc hs))
  rw [hord, ← D.external_eq] at hne
  obtain ⟨v, hv⟩ := D.promote_direction E hq
  have hz : sumListRat ((wlist (perp (subgroup T P))).map fun d =>
      E.external v (weight c) (c ⊞ d)) = 0 := by
    apply sumListRat_map_zero
    intro d hd
    by_cases h0 : d = zero m
    · rw [h0, plus_zero, E.external_eq hc]
      exact moment_vanish E.S.hb.left_shortest v (by omega)
    have hperp := mem_wlist.mp hd
    have hc' := extend hc hperp
    rw [E.external_eq hc']
    exact moment_vanish E.S.hb.left_shortest v
      (Nat.lt_of_lt_of_le (extend_strict hs hperp h0) (E.full_lower hB hn U hc'))
  rw [D.average E hc hv] at hz
  have hpos : 0 < card (perp (subgroup T P)) :=
    card_pos.mpr ⟨_, (Linear.perp _).zero_mem⟩
  exact False.elim (hne ((Rat.mul_eq_zero.mp hz).resolve_left
    (rat_natCast_ne_zero (Nat.ne_of_gt hpos))))

/-- For any character of the complete set of independent planes, the
two twisted orders equal its weight, including for the trivial character. -/
theorem full_orders (hC : TwoPartBound) (hB : L.loss b = L.loss w)
    (hr : L.loss w = 2 * k) (hm : m = 3 * k) (hn : L.normNat b = 4 * k)
    (U : Triangles T.H k) (hc : Functional T.H (List.finRange m) c) :
    E.M.twistedOrder (E.twist hc) E.B = weight c ∧
      E.M.twistedOrder (E.twist hc) E.W = weight c := by
  have hnb : L.normNat b = 2 * L.loss w := by omega
  have hs := selected_on U c
  obtain ⟨D⟩ := project E.ortho (selected_nodup U c) (fun i _ => U.two i)
  have ho := D.b_order hC hB hr hm hnb (restrict_char hc hs)
    (even_weights (selected_relation U c) c) (evens_length _)
    (selected_closed U c) (selected_length U hc)
  have hb := E.compare_orders D hB hnb U hc hs ho
  refine ⟨hb, ?_⟩
  have he := (E.equal_deficits hB hc (even_weights (full_relation U) c) (evens_length _)).1
  have hw := E.norm
  rw [List.length_finRange] at hw
  have := T.length_eq
  have := (L.sigma_parity T.hw).2
  have := E.norm_B
  have := E.M.twistedOrder_le_norm E.S.hb.left_shortest (E.twist hc)
  have := E.M.twistedOrder_le_norm E.S.hw (E.twist hc)
  unfold twistedDeficit at he
  omega

end FJ.Lattices.LongShadows.IntLattice.LeadingList.Bulk
