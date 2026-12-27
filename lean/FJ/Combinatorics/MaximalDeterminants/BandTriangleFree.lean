import FJ.Combinatorics.MaximalDeterminants.BandTriangles

/-! Excluding positive triangles, and the vanishing cubic trace. -/

namespace FJ.MaxDet.Band

variable {α β : Type} [DecidableEq α] [DecidableEq β] {I : List α} {J : List β}
  {H : Matrix α β} {n t : Rat}

theorem Both.positive_edge (g : Both I J H n)
    (b : Window (energy I I (quarter J H n)) n t) (z : 0 < energy I I (quarter J H n))
    {i k : α} (hi : i ∈ I) (hk : k ∈ I) {x : Rat} (sx : Sign x) (q : x*quarter J H n i k = 1) :
    n ≤ x*coupling I J H n i k := by
  have t : x = quarter J H n i k := by unfold Sign at sx; grind
  have f : 0 ≤ x*gram I (quarter J H n) i k := by
    rw [gram_at,dot,← mul_total,t]
    apply total_nonneg
    intro l hl
    rw [quarter_symm J H n i l,quarter_symm J H n k l,← Rat.mul_assoc]
    exact g.no_negative b z hi hk hl
  rw [coupling_eq g.toShape i hk,Rat.mul_add,← Rat.mul_assoc,Rat.mul_comm x n,Rat.mul_assoc,q]
  grind

theorem Both.positive_cost (g : Both I J H n)
    (b : Window (energy I I (quarter J H n)) n t) (z : 0 < energy I I (quarter J H n))
    {i k l : α} (hi : i ∈ I) (hk : k ∈ I) (hl : l ∈ I)
    (x : Sign (quarter J H n i k)) (y : Sign (quarter J H n l i))
    (u : quarter J H n i k * quarter J H n l i * quarter J H n l k = 1) :
    let A := quarter J H n
    3*n ≤ 2*energy I I A + 4*rowCost I A i := by
  have e := (g.triangle_cut hi hk hl x y).2
  have d₁ := g.positive_edge b z hi hk x x.square
  have d₂ := g.positive_edge b z hl hk (x.mul y) u
  have d₃ := g.positive_edge b z hl hi y y.square
  rw [coupling_eq g.toShape i hi,g.quarter_zero hi,gram_at] at e
  dsimp only
  unfold rowCost
  grind

theorem Both.triangle_free (g : Both I J H n)
    (b : Window (energy I I (quarter J H n)) n t) (z : 0 < energy I I (quarter J H n))
    {i k l : α} (hi : i ∈ I) (hk : k ∈ I) (hl : l ∈ I) :
    let A := quarter J H n
    A i k*A l i*A l k = 0 := by
  intro A
  by_cases f : A i k*A l i*A l k = 0
  · exact f
  have x := int_ternary (g.quarter_integral g.rowU i hi k hk)
    (g.ternary b z hi hk) (by change A i k ≠ 0; grind)
  have y := int_ternary (g.quarter_integral g.rowU l hl i hi)
    (g.ternary b z hl hi) (by change A l i ≠ 0; grind)
  have w := int_ternary (g.quarter_integral g.rowU l hl k hk)
    (g.ternary b z hl hk) (by change A l k ≠ 0; grind)
  have v := g.no_negative b z hi hk hl
  have u : A i k*A l i*A l k = 1 := by
    rcases (x.mul y).mul w with u|u
    · exact u
    dsimp only at v; grind
  obtain ⟨p,q,r⟩ := distinct_three g.toShape hi hk hl f
  have v := g.triple_bound b z hi hk hl p q r
  have a := g.positive_cost b z hi hk hl x y u
  have c := g.positive_cost b z hl hi hk y (by rwa [quarter_symm J H n k l])
    (by rw [quarter_symm J H n k l,quarter_symm J H n k i]; grind)
  have d := g.positive_cost b z hk hl hi (by rwa [quarter_symm J H n k l]) x
    (by rw [quarter_symm J H n k l,quarter_symm J H n i l]; grind)
  dsimp only at v a c d
  have := cost_nonneg I (quarter J H n) i
  have := cost_nonneg I (quarter J H n) k
  have := cost_nonneg I (quarter J H n) l
  grind

theorem Both.zero_line (g : Both I J H n) (b : Window (energy I I (quarter J H n)) n t)
    (z : 0 < energy I I (quarter J H n)) {i : α} (hi : i ∈ I) :
    let A := quarter J H n
    form I A (A i) = 0 := by
  simp only [form,mv,dot,← total_mul]
  have v (k : α) (hk : k ∈ I) :
      total I (fun l => quarter J H n k l * quarter J H n i l * quarter J H n i k) = 0 := by
    rw [total_congr (g := fun _ => 0) (by
      intro l hl
      rw [quarter_symm J H n k l,quarter_symm J H n i l]
      have f := g.triangle_free b z hi hk hl
      dsimp only at f; grind)]
    simp
  rw [total_congr v]; simp

theorem Both.cube_zero (g : Both I J H n) (b : Window (energy I I (quarter J H n)) n t)
    (z : 0 < energy I I (quarter J H n)) : trCube I (quarter J H n) = 0 := by
  rw [cube_lines (quarter_symm _ _ _),total_congr (fun _ hi => g.zero_line b z hi)]
  simp

theorem Both.sharp_lower (g : Both I J H n) (z : 0 < energy I I (quarter J H n)) :
    n ≤ energy I I (quarter J H n) := by
  have p := g.pos
  by_cases b : energy I I (quarter J H n) ≤ 33*n/32
  · have u := g.estimate
    dsimp only at u
    rw [g.cube_zero (narrow g.large b) z,Rat.mul_zero,Rat.add_zero] at u
    exact Rat.le_of_mul_le_mul_right u z
  grind

end FJ.MaxDet.Band
