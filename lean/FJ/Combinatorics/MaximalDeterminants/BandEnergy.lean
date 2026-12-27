import FJ.Combinatorics.MaximalDeterminants.BandLink

/-! Entrywise, rowwise and total bounds for the common product AH = HB. -/

namespace FJ.MaxDet.Band

variable {α β : Type} {I : List α} {J : List β} {H : Matrix α β} {n : Rat}

theorem int_abs {x : Rat} (h : Integral x) : AbsLe x (x*x) := by
  have := int_square x h; unfold AbsLe; grind

variable [DecidableEq α]

theorem Both.entry (g : Both I J H n) {i : α} {j : β} (hi : i ∈ I) (hj : j ∈ J) :
    AbsLe (transport I J H n i j) (rowCost I (quarter J H n) i) := by
  apply AbsLe.total
  intro k hk
  have f := (int_abs (g.quarter_integral g.rowU i hi k hk)).mul (g.signs k hk j hj).absLe
  rwa [Rat.mul_one] at f

theorem Both.lower_row (g : Both I J H n)
    (b : energy I I (quarter J H n) ≤ 33*n/32) (i : α) :
    13*n/15*rowCost I (quarter J H n) i ≤ rowCost J (transport I J H n) i := by
  let A := quarter J H n
  have v := g.large
  have t := Rat.mul_le_mul_of_nonneg_right v (Rat.le_of_lt g.pos)
  have f := form_control (A := A) (show 0 ≤ n/30 by grind)
    (show energy I I A ≤ n/30*(n/30) by unfold A; grind) (A i)
  rw [g.gain_row]
  unfold rowCost
  have r := f.1
  unfold A at r; grind

variable [DecidableEq β]

theorem Both.entry_dual (g : Both I J H n) {i : α} {j : β} (hi : i ∈ I) (hj : j ∈ J) :
    AbsLe (transport I J H n i j) (rowCost J (quarter I (transpose H) n) j) := by
  rw [g.link hi hj]
  exact g.transposed.entry hj hi

theorem Both.cell (g : Both I J H n) {i : α} {j : β} (hi : i ∈ I) (hj : j ∈ J) :
    let a := transport I J H n i j
    a*a ≤ rowCost I (quarter J H n) i*rowCost J (quarter I (transpose H) n) j :=
  ((g.entry hi hj).mul (g.entry_dual hi hj)).2

theorem Both.estimate (g : Both I J H n) :
    let A := quarter J H n
    n*energy I I A+4*trCube I A ≤ energy I I A*energy I I A := by
  have f := total_mono (l := I) (fun i hi => total_mono (l := J)
    (fun j hj => g.cell hi hj))
  simp only [mul_total,total_mul,cost_sum,g.energy_dual] at f
  dsimp only; rw [← g.transport_energy]
  exact f

theorem Both.conjugate_bound (g : Both I J H n) {i k : α} (hi : i ∈ I) (hk : k ∈ I) :
    let A := quarter J H n
    AbsLe (n*A i k + 4*gram I A i k) (energy I I A) := by
  dsimp only; rw [← g.conjugate i hk,← g.energy_dual,← cost_sum]
  apply AbsLe.total
  intro j hj
  have f := (g.entry_dual hi hj).mul (g.signs k hk j hj).absLe
  rwa [Rat.mul_one] at f

theorem Both.diagonal_bound (g : Both I J H n) {i : α} (hi : i ∈ I) :
    let A := quarter J H n
    4*rowCost I A i ≤ energy I I A := by
  have f := (g.conjugate_bound hi hi).2
  rw [g.quarter_zero hi,Rat.mul_zero,Rat.zero_add] at f
  exact f

theorem Both.row_budget (g : Both I J H n) {i : α} (_hi : i ∈ I) :
    let A := quarter J H n
    let B := quarter I (transpose H) n
    let Y := transport I J H n
    let s := rowCost I A i
    total J (fun j => s*rowCost J B j-Y i j*Y i j) = s*energy I I A-rowCost J Y i := by
  dsimp only; rw [total_sub,mul_total,cost_sum,g.energy_dual]
  rfl

end FJ.MaxDet.Band
