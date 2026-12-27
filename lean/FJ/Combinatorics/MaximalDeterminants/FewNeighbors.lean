import FJ.Combinatorics.MaximalDeterminants.ActiveRows

/-! A bounded valency leaves many orthogonal pairs among the active rows. -/

namespace FJ.MaxDet.Band

variable {α β : Type} [DecidableEq α] [DecidableEq β] {I : List α} {J : List β}
  {H : Matrix α β} {n a : Rat} {i k l : α}

theorem Valency.one_edge (g : Valency I J H n a) :
    ∃ i ∈ I, ∃ k ∈ I, quarter J H n i k ≠ 0 := by
  obtain ⟨i,hi,p⟩ := cost_pos_some g.positive
  exact ⟨i,hi,cost_neighbor p⟩

theorem Valency.at_most_four (g : Valency I J H n a) : a ≤ 4 := by
  obtain ⟨i,hi,k,hk,e⟩ := g.one_edge
  obtain ⟨b,v,q⟩ := g.multiple hi hk (dot_pos hk e) (dot_pos hi (by rwa [quarter_symm J H n k i]))
  rw [g.adjacent hi hk e] at q
  have t := (g.edge hi hk e).square
  have z : b ≠ 0 := by intro r; rw [r] at q; grind
  have p := Rat.mul_le_mul_of_nonneg_left (v.unit_gap z) (sq_nonneg a)
  apply sq_le _ (by decide)
  have f := congrArg (fun x : Rat => x*x) q
  grind

/-- Count paths of length one or two, allowing repeated end points. -/
def paths (I : List α) (A : Matrix α α) (i l : α) :=
  A i l*A i l + total I (fun k => A i k*A i k*(A k l*A k l))

omit [DecidableEq α] in
theorem paths_nonneg (I : List α) (A : Matrix α α) (i l : α) : 0 ≤ paths I A i l :=
  Rat.add_nonneg (sq_nonneg _) (total_nonneg fun _ _ => Rat.mul_nonneg (sq_nonneg _) (sq_nonneg _))

omit [DecidableEq β] in
theorem Tight.path_count (g : Tight I J H n) (hi : i ∈ I) (hl : l ∈ I)
    (e : coupling I J H n i l ≠ 0) : 1 ≤ paths I (quarter J H n) i l := by
  let A := quarter J H n
  have h (k : α) (hk : k ∈ I) : Integral (A k l) := g.quarter_integral g.rowU k hk l hl
  have p : Integral (paths I A i l) := (Integral.mul (h i hi) (h i hi)).add
    (integral_sum fun k hk =>
      let q := g.quarter_integral g.rowU i hi k hk
      (q.mul q).mul ((h k hk).mul (h k hk)))
  have b := paths_nonneg I A i l
  have s : paths I A i l ≠ 0 := by
    intro w
    have q (k : α) (_ : k ∈ I) : 0 ≤ A i k*A i k*(A k l*A k l) :=
      Rat.mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have t := total_nonneg q
    have u := sq_nonneg (A i l)
    unfold paths at w
    have f := (total_zero_iff q).mp (by grind)
    have r : gram I A i l = 0 := by
      rw [gram_at,dot,total_congr (g := fun _ => 0) (by
        intro k hk
        have v := f k hk
        rw [show A l k = A k l from quarter_symm J H n l k]
        have v' : A i k*A k l*(A i k*A k l) = 0 := by grind
        exact (Rat.mul_eq_zero.mp v').elim id id)]
      simp
    have v : A i l = 0 := by
      have v' : A i l*A i l = 0 := by grind
      exact (Rat.mul_eq_zero.mp v').elim id id
    apply e
    rw [coupling_eq g.toShape i hl]; unfold A at v r
    rw [v,r]; grind
  obtain ⟨m,r⟩ := p.natural b
  have o : 0 < m := by
    by_cases v : m = 0
    · subst m; simp at r; exact False.elim (s r)
    omega
  rw [show paths I (quarter J H n) i l = (m : Rat) from r]
  exact Rat.natCast_le_natCast.mpr (show 1 ≤ m from o)

theorem Valency.path_total (g : Valency I J H n a) (hi : i ∈ I) :
    total I (paths I (quarter J H n) i) ≤ 20 := by
  let A := quarter J H n
  have v := g.at_most_four
  have q (k : α) (hk : k ∈ I) : A i k*A i k * rowCost I A k ≤ A i k*A i k * 4 :=
    Rat.mul_le_mul_of_nonneg_left (Rat.le_trans (g.row_le hk) v) (sq_nonneg _)
  have w := total_mono q
  rw [total_mul] at w
  have y : rowCost I A i ≤ 4 := Rat.le_trans (g.row_le hi) v
  unfold paths
  rw [total_add,total_comm]
  simp only [mul_total]
  unfold A rowCost dot at w y
  grind

end FJ.MaxDet.Band
