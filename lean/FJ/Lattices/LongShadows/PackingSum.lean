import FJ.Lattices.LongShadows.Algebra

/-!
# Reindexing a sum by a family of equal fibers

A summand may vanish off the image. This is used both for the integral
coordinate selector and for projection onto a smaller label subgroup.
-/

namespace FJ.Lattices.LongShadows.IntLattice.LeadingList.Bulk

open Classical

variable {α β γ : Type}

private theorem sum_at (xs : List α) (hx : xs.Nodup) {x : α} (hm : x ∈ xs)
    (Q : α → Prop) [DecidablePred Q] (hq : Q x)
    (hu : ∀ z ∈ xs, Q z → z = x) (g : α → Rat) :
    sumListRat (xs.map fun z => if Q z then g z else 0) = g x := by
  refine Eq.trans ?_ ((sumListRat_map_single xs hx x g).trans (if_pos hm))
  apply sumListRat_map_congr
  intro z hz
  by_cases h : Q z
  · rw [hu z hz h, if_pos hq, if_pos rfl]
  · have hn : z ≠ x := fun e => h (e ▸ hq)
    rw [if_neg h, if_neg hn]

/-- Reindex along a relation that is single-valued and injective. -/
theorem sum_graph (xs : List α) (ys : List β) (hx : xs.Nodup) (hy : ys.Nodup)
    (R : α → β → Prop) (f : α → Rat) (g : β → Rat)
    (lift : ∀ x ∈ xs, ∃ y ∈ ys, R x y)
    (cover : ∀ y ∈ ys, g y ≠ 0 → ∃ x ∈ xs, R x y)
    (single : ∀ x ∈ xs, ∀ y ∈ ys, ∀ z ∈ ys, R x y → R x z → y = z)
    (inj : ∀ y ∈ ys, ∀ x ∈ xs, ∀ z ∈ xs, R x y → R z y → x = z)
    (agree : ∀ x ∈ xs, ∀ y ∈ ys, R x y → f x = g y) :
    sumListRat (xs.map f) = sumListRat (ys.map g) := by
  let F : α → β → Rat := fun x y => if R x y then g y else 0
  refine Eq.trans ?_ ((sumListRat_map_swap xs ys F).trans ?_)
  · apply sumListRat_map_congr
    intro x h
    obtain ⟨y, k, hr⟩ := lift x h
    exact (agree x h y k hr).trans
      (sum_at ys hy k (R x) hr (fun z hz h' => single x h z hz y k h' hr) g).symm
  · apply sumListRat_map_congr
    intro y h
    by_cases h0 : g y = 0
    · rw [h0]
      exact sumListRat_map_zero _ _ fun _ _ => by simp [F, h0]
    obtain ⟨x, k, hr⟩ := cover y h h0
    exact sum_at xs hx k (fun x => R x y) hr (fun z hz h' => inj y h z hz x k h' hr)
      (fun _ => g y)

def pairs (xs : List α) (ys : List β) : List (α × β) :=
  xs.flatMap fun x => ys.map fun y => (x, y)

theorem mem_pairs {xs : List α} {ys : List β} {p : α × β} :
    p ∈ pairs xs ys ↔ p.1 ∈ xs ∧ p.2 ∈ ys := by
  rcases p with ⟨x, y⟩
  simp [pairs]

private theorem pairs_nodup {xs : List α} {ys : List β} (hx : xs.Nodup) (hy : ys.Nodup) :
    (pairs xs ys).Nodup := by
  induction xs with
  | nil => simp [pairs]
  | cons x xs ih =>
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp hx
    rw [pairs, List.flatMap_cons, List.nodup_append]
    refine ⟨nodup_map_on hy (fun _ _ _ _ h => (Prod.mk.inj h).2), ih ht, ?_⟩
    rintro u hu v hv rfl
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hu
    exact hn (mem_pairs.mp hv).1

private theorem sum_pairs (xs : List α) (ys : List β) (f : α → Rat) :
    sumListRat ((pairs xs ys).map fun p => f p.1) = (ys.length : Rat) * sumListRat (xs.map f) := by
  induction xs with
  | nil => simp [pairs]
  | cons x xs ih =>
    unfold pairs at *
    rw [List.flatMap_cons, List.map_append, sumListRat_append, List.map_map, ih,
      List.map_cons, sumListRat_cons, Rat.mul_add]
    exact congrArg (· + _) (sumListRat_map_const ys (f x))

/-- If every point of the projected class has a fiber indexed by the
same list, the full sum is the projected sum times that list's length. -/
theorem sum_fibers (xs : List α) (ys : List β) (ds : List γ)
    (hx : xs.Nodup) (hy : ys.Nodup) (hd : ds.Nodup)
    (R : α → γ → β → Prop) (f : α → Rat) (g : β → Rat)
    (lift : ∀ x ∈ xs, ∀ d ∈ ds, ∃ y ∈ ys, R x d y)
    (cover : ∀ y ∈ ys, g y ≠ 0 → ∃ x ∈ xs, ∃ d ∈ ds, R x d y)
    (single : ∀ x d y z, R x d y → R x d z → y = z)
    (inj : ∀ y ∈ ys, ∀ x ∈ xs, ∀ d ∈ ds, ∀ z ∈ xs, ∀ e ∈ ds,
      R x d y → R z e y → x = z ∧ d = e)
    (agree : ∀ x ∈ xs, ∀ d ∈ ds, ∀ y ∈ ys, R x d y → f x = g y) :
    (ds.length : Rat) * sumListRat (xs.map f) = sumListRat (ys.map g) := by
  rw [← sum_pairs xs ds]
  apply sum_graph (pairs xs ds) ys (pairs_nodup hx hd) hy (fun p y => R p.1 p.2 y)
  · intro p hp
    obtain ⟨h, k⟩ := mem_pairs.mp hp
    exact lift _ h _ k
  · intro y h h0
    obtain ⟨x, hx, d, hd, he⟩ := cover y h h0
    exact ⟨(x, d), mem_pairs.mpr ⟨hx, hd⟩, he⟩
  · exact fun p _ y _ z _ => single _ _ _ _
  · intro y h p hp q hq hu hv
    obtain ⟨h₁, h₂⟩ := mem_pairs.mp hp
    obtain ⟨h₃, h₄⟩ := mem_pairs.mp hq
    have he := inj y h _ h₁ _ h₂ _ h₃ _ h₄ hu hv
    exact Prod.ext he.1 he.2
  · intro p hp
    obtain ⟨h, k⟩ := mem_pairs.mp hp
    exact agree _ h _ k

end FJ.Lattices.LongShadows.IntLattice.LeadingList.Bulk
