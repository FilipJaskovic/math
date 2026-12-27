import FJ.Combinatorics.MaximalDeterminants.BandCutoff

/-! Equality in the transport bound forces one positive degree on both sides. -/

namespace FJ.MaxDet.Band

variable {α β : Type} {I : List α} {J : List β} {H : Matrix α β} {n a : Rat}

theorem pointwise_eq {f h : α → Rat} (b : ∀ i ∈ I, f i ≤ h i) (e : total I f = total I h) :
    ∀ i ∈ I, f i = h i := by
  have t := (total_zero_iff (l := I) (f := fun i => h i-f i)
    (fun i hi => (Rat.le_iff_sub_nonneg _ _).mp (b i hi))).mp (by rw [total_sub,e]; grind)
  intro i hi; have := t i hi; grind

theorem cost_pos_some {A : Matrix α α} (z : 0 < energy I I A) :
    ∃ i ∈ I, 0 < rowCost I A i := by
  apply Classical.byContradiction
  intro t
  have v := total_mono (l := I) (f := rowCost I A) (g := fun _ => 0)
    (fun i hi => Rat.not_lt.mp (fun r => t ⟨i,hi,r⟩))
  rw [cost_sum,total_const,Rat.mul_zero] at v; grind

theorem cost_neighbor {A : Matrix α α} {i : α} (z : 0 < rowCost I A i) :
    ∃ k ∈ I, A i k ≠ 0 := by
  apply Classical.byContradiction
  intro t
  have v : ∀ k ∈ I, A i k*A i k = 0 := by
    intro k hk
    have q : A i k = 0 := Classical.byContradiction fun r => t ⟨k,hk,r⟩
    rw [q,Rat.mul_zero]
  unfold rowCost dot at z
  rw [total_congr v] at z; simp at z

variable [DecidableEq α] [DecidableEq β]

structure Tight (I : List α) (J : List β) (H : Matrix α β) (n : Rat) : Prop
    extends Both I J H n where
  tight : energy I I (quarter J H n) = n

theorem Tight.transposed (g : Tight I J H n) : Tight J I (transpose H) n :=
  ⟨g.toBoth.transposed,g.energy_dual.trans g.tight⟩

omit [DecidableEq β] in
theorem Tight.positive (g : Tight I J H n) : 0 < energy I I (quarter J H n) := g.tight.symm ▸ g.pos

omit [DecidableEq β] in
theorem Tight.window (g : Tight I J H n) : Window (energy I I (quarter J H n)) n (n/30) :=
  narrow g.large (by rw [g.tight]; have := g.pos; grind)

theorem Tight.edge (g : Tight I J H n) {i k : α} (hi : i ∈ I) (hk : k ∈ I)
    (e : quarter J H n i k ≠ 0) : Sign (quarter J H n i k) :=
  int_ternary (g.quarter_integral g.rowU i hi k hk) (g.ternary g.window g.positive hi hk) e

theorem Tight.energy_cell (g : Tight I J H n) {i : α} {j : β} (hi : i ∈ I) (hj : j ∈ J) :
    let y := transport I J H n i j
    y*y = rowCost I (quarter J H n) i * rowCost J (quarter I (transpose H) n) j := by
  have h := g.row_budget hi
  dsimp only at h
  rw [g.tight,g.gain_row,g.zero_line g.window g.positive hi] at h
  have p := (total_zero_iff (l := J)
    (fun t ht => (Rat.le_iff_sub_nonneg _ _).mp (g.cell hi ht))).mp (by rw [h]; grind) j hj
  dsimp only; grind

theorem Tight.same_cost (g : Tight I J H n) {i : α} {j : β} (hi : i ∈ I) (hj : j ∈ J)
    (p : 0 < rowCost I (quarter J H n) i) (q : 0 < rowCost J (quarter I (transpose H) n) j) :
    rowCost I (quarter J H n) i = rowCost J (quarter I (transpose H) n) j := by
  have u := (g.entry hi hj).square
  have v := (g.entry_dual hi hj).square
  rw [g.energy_cell hi hj] at u v
  exact Rat.le_antisymm (Rat.le_of_mul_le_mul_right v q) (Rat.le_of_mul_le_mul_left u p)

structure Valency (I : List α) (J : List β) (H : Matrix α β) (n a : Rat) : Prop
    extends Tight I J H n where
  aPos : 0 < a
  aSmall : a ≤ n/30
  aInt : Integral a
  rCost : ∀ i ∈ I, rowCost I (quarter J H n) i = 0 ∨ rowCost I (quarter J H n) i = a
  cCost : ∀ j ∈ J, rowCost J (quarter I (transpose H) n) j = 0 ∨ rowCost J (quarter I (transpose H) n) j = a

theorem Valency.transposed (g : Valency I J H n a) : Valency J I (transpose H) n a :=
  ⟨g.toTight.transposed,g.aPos,g.aSmall,g.aInt,g.cCost,g.rCost⟩

theorem Tight.regular (g : Tight I J H n) : ∃ a : Rat, Valency I J H n a := by
  have t := g.pos
  have b := g.window.sq
  obtain ⟨i,hi,p,w⟩ := small_cost (quarter_symm J H n) g.positive
    (show 0 < n/30 by grind) (c := 1)
    (fun _ hk _ hl => by have := (g.ternary g.window g.positive hk hl).square; grind)
    (by grind)
  obtain ⟨j,hj,q⟩ := cost_pos_some g.transposed.positive
  refine ⟨_,g,p,w,?_,?_,?_⟩
  · exact integral_sum fun k hk =>
      let v := g.quarter_integral g.rowU i hi k hk
      v.mul v
  · intro k hk
    by_cases v : 0 < rowCost I (quarter J H n) k
    · exact .inr ((g.same_cost hk hj v q).trans (g.same_cost hi hj p q).symm)
    exact .inl (Rat.le_antisymm (Rat.not_lt.mp v) (cost_nonneg _ _ _))
  intro l hl
  by_cases v : 0 < rowCost J (quarter I (transpose H) n) l
  · exact .inr (g.same_cost hi hl p v).symm
  exact .inl (Rat.le_antisymm (Rat.not_lt.mp v) (cost_nonneg _ _ _))

end FJ.MaxDet.Band
