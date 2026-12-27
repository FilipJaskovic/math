import FJ.Combinatorics.MaximalDeterminants.BatchChoice

/-! A row observation uses selected columns together with one row.
The same batch is used at every retained position. -/

namespace FJ.MaxDet.Recovery

variable {α β γ : Type} {I R E : List α} {J C L : List β} {S X F : Matrix α β}
  {n b k : Rat} {a : Nat}

def signal (C : List β) (S F : Matrix α β) (f : β → γ) (x : γ → Bool) (r : Nat)
    (i : α) (j : β) (w : α) := r*(1000*(mm C S (transpose (keep f x F)) i w*S w j))

theorem signal_mean (p : 0 < R.length) (C : List β) (S F : Matrix α β) (f : β → γ)
    (x : γ → Bool) (i : α) (j : β) :
    (Draw.uniform R p).avg (signal C S F f x R.length i j) = 1000*sketch R C S F f x i j := by
  change (R.length : Rat)⁻¹ * total R (signal C S F f x R.length i j) = _
  unfold signal
  rw [mul_total,mul_total,← Rat.mul_assoc,Rat.inv_mul_cancel _ (Rat.ne_of_gt
    (Rat.natCast_pos.mpr p)),Rat.one_mul]
  rfl

theorem signal_second (p : 0 < R.length) (h : Signs S R C) (F : Matrix α β) (f : β → γ)
    (x : γ → Bool) (i : α) {j : β} (hj : j ∈ C) :
    (Draw.uniform R p).avg (fun w => signal C S F f x R.length i j w * signal C S F f x R.length i j w) =
      1000000*R.length*gram R (mm C S (transpose (keep f x F))) i i := by
  let Y := mm C S (transpose (keep f x F))
  have e (w : α) (hw : w ∈ R) :
      signal C S F f x R.length i j w * signal C S F f x R.length i j w =
        (R.length : Rat) * (1000000*R.length*(Y i w*Y i w)) := by
    have := (h w hw j hj).square_mul (Y i w)
    change R.length*(1000*(Y i w*S w j))*(R.length*(1000*(Y i w*S w j))) = _
    grind
  unfold Draw.uniform
  dsimp only
  rw [total_congr e,mul_total,mul_total,← Rat.mul_assoc,
    Rat.inv_mul_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr p)),Rat.one_mul]
  rfl

namespace Thin
variable [DecidableEq α] (w : Thin I J S n b R E C L X k)
include w

theorem row_fraction : n ≤ 2*(R.length : Rat) := by
  have t := Rat.mul_le_mul_of_nonneg_left w.budget (show 0 ≤ (E.length : Rat) from Rat.natCast_nonneg)
  have := w.rsize
  have := w.lost
  have := w.pos
  grind

theorem row_pos : 0 < R.length := Rat.natCast_pos.mp (by have := w.row_fraction; have := w.pos; grind)

theorem row_budget : (Draw.uniform R w.row_pos).avg (fun i => gram C (subM X S) i i) ≤ 2*k := by
  change (R.length : Rat)⁻¹ * energy R C (subM X S) ≤ 2*k
  have p := Rat.natCast_pos.mpr w.row_pos
  apply Rat.le_of_mul_le_mul_left _ p
  rw [← Rat.mul_assoc,Rat.mul_inv_cancel _ (Rat.ne_of_gt p),Rat.one_mul]
  have := w.cost
  have := Rat.mul_le_mul_of_nonneg_left w.row_fraction (Rat.le_of_lt w.kpos)
  grind

theorem light_rows (f : β → γ) (x : γ → Bool) (s : 2000000000000*k ≤ a) :
    ∃ U : List α, 1000*(U.length : Rat) ≤ n ∧ ∀ i ∈ R, i ∉ U → ∀ j ∈ C,
      let y := signal C S (subM X S) f x R.length i j
      960*(Draw.uniform R w.row_pos).avg (fun u => y u*y u) ≤ a*n*n := by
  have t := sketch_cost w.main_op w.pos w.cost f x
  have v := Rat.mul_pos w.kpos w.pos
  obtain ⟨U,l,g⟩ := trim_rows (J := R) (A := mm C S (transpose (keep f x (subM X S)))) w.dr w.pos
    (show 0 ≤ 2*k*n by grind) (by grind)
  refine ⟨U,l,fun i hi e j hj => ?_⟩
  dsimp only
  rw [signal_second w.row_pos w.kept _ _ _ _ hj]
  have u : (R.length : Rat) ≤ n := by
    have := w.rsize; have : 0 ≤ (E.length : Rat) := Rat.natCast_nonneg; grind
  have y := mul_mono Rat.natCast_nonneg (dot_nonneg _ _) u (g i hi e)
  have := Rat.mul_le_mul_of_nonneg_right s (sq_nonneg n)
  have := Rat.mul_nonneg (Rat.le_of_lt w.kpos) (sq_nonneg n)
  rw [gram_at]
  grind

end Thin
end FJ.MaxDet.Recovery
