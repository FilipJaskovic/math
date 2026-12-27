import FJ.Combinatorics.MaximalDeterminants.SmallDegree

/-! A bound for the sum of any prescribed degrees on either side. -/

namespace FJ.MaxDet.Band

variable {α β : Type} [DecidableEq α] [DecidableEq β]
  {I : List α} {J K : List β} {H : Matrix α β} {n a t E : Rat}

structure Window (E n t : Rat) : Prop where
  pos : 0 ≤ t
  sq : E ≤ t*t
  width : 14*(E+4*t) < 17*n

theorem narrow (g : 1024 ≤ n) (e : E ≤ 33*n/32) : Window E n (n/30) := by
  have v := Rat.mul_le_mul_of_nonneg_right g (show 0 ≤ n by grind)
  constructor <;> grind

omit [DecidableEq β] in
theorem Both.cell_degree (g : Both I J H n) (i : α) {j : β} (hj : j ∈ J) :
    let A := quarter J H n
    let x := transport I J H n i j
    x*x ≤ rowCost I A i * rowCost I (supp A) i := by
  let A := quarter J H n
  let y (k : α) := supp A i k * H k j
  have p := cauchy_dot I (A i) y
  have f : dot I (A i) y = transport I J H n i j := by
    apply total_congr
    intro k _
    change A i k * y k = A i k * H k j
    unfold y supp; split <;> grind
  have w : dot I y y = rowCost I (supp A) i := by
    apply total_congr
    intro k hk
    have := (g.signs k hk j hj).square
    unfold y; grind
  rw [w,f] at p
  exact p

theorem Both.some_columns (g : Both I J H n) {i : α} (hi : i ∈ I)
    (p : 0 < rowCost I (quarter J H n) i) (d : K.Nodup) (u : K ⊆ J)
    (q : a*rowCost I (quarter J H n) i ≤ rowCost J (transport I J H n) i) :
    total K (rowCost J (quarter I (transpose H) n)) ≤
      K.length * rowCost I (supp (quarter J H n)) i + energy I I (quarter J H n)-a := by
  let s := rowCost I (quarter J H n) i
  let Y := transport I J H n
  let v := rowCost J (quarter I (transpose H) n)
  have f (j : β) (hj : j ∈ J) : 0 ≤ s*v j-Y i j*Y i j := by
    exact (Rat.le_iff_sub_nonneg _ _).mp (g.cell hi hj)
  have r := total_subset d u f
  rw [g.row_budget hi,total_sub,mul_total] at r
  have b := total_mono (l := K) (fun j hj => g.cell_degree i (u hj))
  rw [total_const] at b
  apply Rat.le_of_mul_le_mul_left _ p
  unfold v s Y at r
  grind

theorem Both.column_budget (g : Both I J H n)
    (b : Window (energy I I (quarter J H n)) n t) (z : 0 < energy I I (quarter J H n))
    (d : K.Nodup) (u : K ⊆ J) :
    total K (rowCost J (quarter I (transpose H) n)) ≤
      energy I I (quarter J H n) - n + (4+K.length)*t := by
  obtain ⟨i,hi,p,w⟩ := small_degree (quarter_symm J H n) z b.pos
    (g.quarter_integral g.rowU) b.sq
  have q : (n-4*t)*rowCost I (quarter J H n) i ≤ rowCost J (transport I J H n) i := by
    have r := (form_control b.pos b.sq (quarter J H n i)).1
    rw [g.gain_row]; unfold rowCost; grind
  have k := g.some_columns hi p d u q
  have := Rat.mul_le_mul_of_nonneg_left w (show 0 ≤ (K.length : Rat) from Rat.natCast_nonneg)
  grind

theorem Both.row_budget_set (g : Both I J H n)
    (b : Window (energy I I (quarter J H n)) n t) (z : 0 < energy I I (quarter J H n))
    {L : List α} (d : L.Nodup) (u : L ⊆ I) :
    total L (rowCost I (quarter J H n)) ≤ energy I I (quarter J H n) - n + (4+L.length)*t := by
  rw [← g.energy_dual] at b z ⊢
  exact g.transposed.column_budget b z d u

theorem Both.ternary (g : Both I J H n)
    (b : Window (energy I I (quarter J H n)) n t) (z : 0 < energy I I (quarter J H n))
    {i k : α} (hi : i ∈ I) (hk : k ∈ I) : AbsLe (quarter J H n i k) 1 := by
  by_cases r : i = k
  · subst k; rw [g.quarter_zero hi]; exact .zero (by decide)
  have f := g.row_budget_set b z (L := [i,k]) (by simp [r]) (by simp [hi,hk])
  simp only [total_cons,total_nil,List.length_cons,List.length_nil] at f
  have v := g.pos
  have u := b.width
  exact g.from_two_costs hi hk (m := 1) (by rw [Rat.natCast_ofNat]; grind)

theorem Both.triple_bound (g : Both I J H n)
    (b : Window (energy I I (quarter J H n)) n t) (z : 0 < energy I I (quarter J H n))
    {i j k : α} (hi : i ∈ I) (hj : j ∈ I) (hk : k ∈ I)
    (r : i ≠ j) (s : i ≠ k) (p : j ≠ k) :
    let A := quarter J H n
    6*energy I I A + 8*(rowCost I A i + rowCost I A j + rowCost I A k) < 9*n := by
  have f := g.row_budget_set b z (L := [i,j,k]) (by simp [r,s,p]) (by simp [hi,hj,hk])
  simp only [total_cons,total_nil,List.length_cons,List.length_nil] at f
  have := b.width
  dsimp only; grind

end FJ.MaxDet.Band
