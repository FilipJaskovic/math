import FJ.Lattices.LongShadows.PackingOrders

/-!
# Simultaneous projection and the quadratic replacement moment

`LeadingList.selector` proves Lemma 9.1. In a union of independent
triangles, `Bulk.full_orders` gives the exact order for every character.
Here we lift the degree-two moment of a character on one plane. The
direction occurs twice by polarization. Expanding it in first-layer
forms will give the two replacement positions.
-/

namespace FJ.Lattices.LongShadows.IntLattice.LeadingList

open Classical FJ.BinaryShadows Circuits

variable {m n k : Nat} {L : IntLattice n} {a b w : IntVec n}

private theorem pair_functional {H : IntVec m → Prop} {i j : Fin m}
    (htri : ∀ x : IntVec m, H x → x i % 2 = x j % 2) :
    Functional H (List.finRange m) (unit i ⊞ unit j) := by
  refine ⟨Bulk.on_full _, ?_⟩
  intro x _ hx
  have he := htri _ hx
  rw [dot_add, dot_unit, dot_unit]
  cases hi : x i <;> cases hj : x j <;> simp [bits, hi, hj] at he ⊢

private theorem positives_pair {i j : Fin m} (hne : i ≠ j) :
    Bulk.positives (List.finRange m) (unit i ⊞ unit j) =
      (List.finRange m).filter fun l => decide (l ≠ i ∧ l ≠ j) := by
  apply List.filter_congr
  intro l _
  by_cases hi : l = i
  · simp [unit, hi, Ne.symm hne]
  · by_cases hj : l = j
    · simp [unit, hj, hne]
    · simp [unit, hi, hj, Ne.symm hi, Ne.symm hj]

/-- Omitting the two indicated positions of a triangle leaves a nonzero
quadratic moment in directions orthogonal to the entire leading list. -/
theorem replacement_moment (T : L.LeadingList a b w m) (hC : TwoPartBound)
    (hB : L.loss b = L.loss w) (hr : L.loss w = 2 * k) (hm : m = 3 * k)
    (ho : ∀ i j, L.dotQ (T.f i) (T.f j) = if i = j then 1 else 0)
    (hn : L.normNat b = 4 * k) (U : Triangles T.H k) (i j : Fin m) (hne : i ≠ j)
    (htri : ∀ x : IntVec m, T.H x → x i % 2 = x j % 2) :
    ∃ p q : RatVec n, (∀ l, L.dotQ (T.f l) p = 0 ∧ L.dotQ (T.f l) q = 0) ∧
      sumListRat ((L.shortestLifts w).map fun x =>
        L.ordinarySign w x * L.dotQ p (ofInt x) * L.dotQ q (ofInt x) *
          (((List.finRange m).filter fun l => decide (l ≠ i ∧ l ≠ j)).map (T.s x)).prod) ≠ 0 := by
  obtain ⟨E⟩ := Bulk.project ho (List.nodup_finRange _) (fun l _ => U.two l)
  have hc := pair_functional htri
  have ht := (E.full_orders hC hB hr hm hn U hc).2
  rw [weight_insert (by simp [unit, Ne.symm hne]), weight_unit] at ht
  obtain ⟨q, hq, hne'⟩ := Bulk.witness E.S.hw (E.twist hc)
  rw [ht] at hne'
  have hv : ∀ l, L.dotQ (T.f l) (E.emb q) = 0 := by
    intro l
    rw [L.dotQ_comm]
    exact E.face_W.perp_U hq l (List.mem_finRange l)
  refine ⟨E.emb q, E.emb q, fun l => ⟨hv l, hv l⟩, ?_⟩
  have hs := E.face_W.lift_moment hc (Bulk.mask_bound_w T _ _) hq 2
  intro hz
  apply hne'
  apply (Rat.mul_eq_zero.mp (hs.trans ?_)).resolve_left E.kernel_card_ne
  refine Eq.trans (sumListRat_map_congr _ ?_) hz
  intro x _
  rw [Bulk.retain, positives_pair hne, L.dotQ_comm (ofInt x)]
  unfold s
  simp only [Bulk.kill, List.map_nil, List.prod_nil, Rat.pow_succ, Rat.pow_zero]
  grind

end FJ.Lattices.LongShadows.IntLattice.LeadingList
