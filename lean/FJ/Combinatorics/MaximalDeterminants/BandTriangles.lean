import FJ.Combinatorics.MaximalDeterminants.TriangleCut

/-! The three rotated cuts exclude triangles of negative sign. -/

namespace FJ.MaxDet.Band

variable {α β : Type} {I : List α} {J : List β} {H : Matrix α β} {n : Rat}

theorem int_ternary {x : Rat} (h : Integral x) (t : AbsLe x 1) (e : x ≠ 0) : Sign x := by
  have a := h.unit_gap e
  have b := t.square
  exact Sign.of_sq (by grind)

theorem signed_gram {A : Matrix α α} {x : Rat} (s : Sign x) (I : List α) (i j : α) :
    x*gram I A i j ≤ (rowCost I A i+rowCost I A j)/2 := by
  have q := (s.absLe.mul (gram_control I A i j)).2
  rwa [Rat.one_mul] at q

variable [DecidableEq α] [DecidableEq β]

omit [DecidableEq β] in
theorem Both.neg_edge (g : Both I J H n) {i j : α} (hj : j ∈ I)
    {x : Rat} (sx : Sign x) (e : x*quarter J H n i j = -1) :
    let A := quarter J H n
    x*coupling I J H n i j ≤ -n+2*(rowCost I A i + rowCost I A j) := by
  have f := signed_gram (A := quarter J H n) sx I i j
  rw [coupling_eq g.toShape i hj,Rat.mul_add,show x*(n*quarter J H n i j) = -n by
    rw [← Rat.mul_assoc,Rat.mul_comm x n,Rat.mul_assoc,e]; grind]
  grind


theorem Both.negative_cost (g : Both I J H n)
    {i k l : α} (hi : i ∈ I) (hk : k ∈ I) (hl : l ∈ I)
    (x : Sign (quarter J H n i k)) (y : Sign (quarter J H n l i))
    (u : quarter J H n i k * quarter J H n l i * quarter J H n l k = -1) :
    let A := quarter J H n
    3*n ≤ 2*energy I I A + 4*(rowCost I A k + rowCost I A l) := by
  let A := quarter J H n
  have a : Sign (-A i k) := by unfold A; unfold Sign at *; grind
  have c : Sign (-A l i) := by unfold A; unfold Sign at *; grind
  have e := (g.triangle_cut hi hk hl a c).1
  have d₁ := g.neg_edge (i := i) hk a (by unfold A; have := x.square; grind)
  have d₂ := g.neg_edge (i := l) hk (a.mul c) (by unfold A; grind)
  have d₃ := g.neg_edge (i := l) hi c (by unfold A; have := y.square; grind)
  rw [coupling_eq g.toShape i hi,g.quarter_zero hi,gram_at] at e
  dsimp only at d₁ d₂ d₃ ⊢
  unfold rowCost at *
  grind

variable {t : Rat}

omit [DecidableEq β] in
theorem distinct_three (g : Shape I J H n)
    {i k l : α} (hi : i ∈ I) (hk : k ∈ I) (hl : l ∈ I)
    (e : quarter J H n i k * quarter J H n l i * quarter J H n l k ≠ 0) :
    i ≠ k ∧ i ≠ l ∧ k ≠ l := by
  refine ⟨?_,?_,?_⟩
  · intro r; subst k; rw [g.quarter_zero hi] at e; grind
  · intro r; subst i; rw [g.quarter_zero hl] at e; grind
  intro r; subst l; rw [g.quarter_zero hk] at e; grind

theorem Both.no_negative (g : Both I J H n)
    (b : Window (energy I I (quarter J H n)) n t) (z : 0 < energy I I (quarter J H n))
    {i k l : α} (hi : i ∈ I) (hk : k ∈ I) (hl : l ∈ I) :
    let A := quarter J H n
    0 ≤ A i k*A l i*A l k := by
  intro A
  by_cases f : A i k*A l i*A l k = 0
  · rw [f]; exact Rat.le_refl
  have x := int_ternary (g.quarter_integral g.rowU i hi k hk)
    (g.ternary b z hi hk) (by change A i k ≠ 0; grind)
  have y := int_ternary (g.quarter_integral g.rowU l hl i hi)
    (g.ternary b z hl hi) (by change A l i ≠ 0; grind)
  have w := int_ternary (g.quarter_integral g.rowU l hl k hk)
    (g.ternary b z hl hk) (by change A l k ≠ 0; grind)
  rcases (x.mul y).mul w with u|u
  · unfold A; rw [u]; decide
  obtain ⟨p,q,r⟩ := distinct_three g.toShape hi hk hl f
  have v := g.triple_bound b z hi hk hl p q r
  have a := g.negative_cost hi hk hl x y u
  have c := g.negative_cost hl hi hk y (by rwa [quarter_symm J H n k l])
    (by rw [quarter_symm J H n k l,quarter_symm J H n k i]; grind)
  have d := g.negative_cost hk hl hi (by rwa [quarter_symm J H n k l]) x
    (by rw [quarter_symm J H n k l,quarter_symm J H n i l]; grind)
  dsimp only at v a c d
  grind

end FJ.MaxDet.Band
