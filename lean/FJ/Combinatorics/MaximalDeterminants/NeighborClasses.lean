import FJ.Combinatorics.MaximalDeterminants.EdgeAlignment

/-! Sums over the disjoint neighborhoods of the support graph. -/

namespace FJ.MaxDet.Band

variable {α β : Type} [DecidableEq α] [DecidableEq β] {I K : List α} {J : List β}
  {H : Matrix α β} {n a : Rat} {i k l : α}

theorem Valency.active (g : Valency I J H n a) (hi : i ∈ I) (hk : k ∈ I)
    (e : quarter J H n i k ≠ 0) : rowCost I (quarter J H n) i = a := by
  have p := dot_pos hk e
  exact (g.rCost i hi).resolve_left (Rat.ne_of_gt p)

theorem Valency.neighbors_square (g : Valency I J H n a) (hi : i ∈ I) (hk : k ∈ I) (hl : l ∈ I)
    (e : quarter J H n i k ≠ 0) (f : quarter J H n i l ≠ 0) {u : α} (hu : u ∈ I) :
    let A := quarter J H n
    A u k*A u k = A u l*A u l := by
  dsimp only
  by_cases r : quarter J H n u k ≠ 0
  · rw [(g.edge hu hk r).square,(g.edge hu hl (g.same_neighbors hi hk hl e f hu r)).square]
  have v : quarter J H n u l = 0 := by
    exact Classical.byContradiction fun z => r (g.same_neighbors hi hl hk f e hu z)
  grind

/-- On the active vertices the common-neighbor classes have size a. The
    induction removes a whole neighborhood, preserving invariance. -/
theorem Valency.group_total (g : Valency I J H n a) (m : Nat) (k : K.length ≤ m)
    (f : α → Rat) (s : ∀ i ∈ I, f i ≠ 0 → i ∈ K) (z : ∀ i ∈ I, Integral (f i))
    (p : ∀ i ∈ I, f i ≠ 0 → 0 < rowCost I (quarter J H n) i)
    (c : ∀ u ∈ I, ∀ i ∈ I, ∀ j ∈ I, quarter J H n u i ≠ 0 →
      quarter J H n u j ≠ 0 → f i = f j) :
    ∃ b : Rat, Integral b ∧ total I f = a*b := by
  induction m generalizing K f with
  | zero =>
    have e : ∀ i ∈ I, f i = 0 := by
      intro i hi
      apply Classical.byContradiction
      intro t
      have l := List.length_pos_of_mem (s i hi t); omega
    exact ⟨0,.zero,by rw [total_congr e]; simp⟩
  | succ m ih =>
    by_cases v : ∃ i ∈ I, f i ≠ 0
    · obtain ⟨i,hi,t⟩ := v
      obtain ⟨r,hr,b⟩ := cost_neighbor (p i hi t)
      let A := quarter J H n
      have w : A r i ≠ 0 := by unfold A; rwa [quarter_symm J H n r i]
      let L := K.filter (fun j => decide (A r j = 0))
      have d : L.length < K.length := List.length_filter_lt_length_iff_exists.mpr
        ⟨i,s i hi t,by simp [w]⟩
      let F := fun l => f l - f i * (A r l * A r l)
      have e (l : α) (hl : l ∈ I) (y : F l ≠ 0) : A r l = 0 ∧ f l ≠ 0 := by
        by_cases x : A r l = 0
        · unfold F at y; exact ⟨x,by grind⟩
        have h := c r hr i hi l hl w x
        have o : A r l * A r l = 1 := (g.edge hr hl x).square
        unfold F at y; grind
      have ss (l : α) (hl : l ∈ I) (y : F l ≠ 0) : l ∈ L :=
        List.mem_filter.mpr ⟨s l hl (e l hl y).2,decide_eq_true (e l hl y).1⟩
      have zz (l : α) (hl : l ∈ I) : Integral (F l) :=
        let u := g.quarter_integral g.rowU r hr l hl
        (z l hl).sub ((z i hi).mul (u.mul u))
      have pp (l : α) (hl : l ∈ I) (y : F l ≠ 0) := p l hl (e l hl y).2
      have cc (u : α) (hu : u ∈ I) (j : α) (hj : j ∈ I) (l : α) (hl : l ∈ I)
          (x : quarter J H n u j ≠ 0) (y : quarter J H n u l ≠ 0) : F j = F l := by
        unfold F A; rw [c u hu j hj l hl x y,g.neighbors_square hu hj hl x y hr]
      obtain ⟨q,hq,eq⟩ := ih (by omega : L.length ≤ m) F ss zz pp cc
      refine ⟨q+f i,hq.add (z i hi),?_⟩
      unfold F at eq
      rw [total_sub,mul_total] at eq
      change total I f - f i * rowCost I A r = a*q at eq
      unfold A at eq; rw [g.active hr hi w] at eq
      grind
    have e : ∀ i ∈ I, f i = 0 := fun i hi => Classical.byContradiction fun t => v ⟨i,hi,t⟩
    exact ⟨0,.zero,by rw [total_congr e]; simp⟩

end FJ.MaxDet.Band
