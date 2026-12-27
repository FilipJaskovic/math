import FJ.Combinatorics.MaximalDeterminants.ColumnWeights

/-! Selection of column groups at a cost of at most n/250 columns. -/

namespace FJ.MaxDet.Recovery

def columnCoin : Coin := ⟨1/1000,by decide +kernel,by decide +kernel⟩

variable {α β γ : Type} {I R E : List α} {J C L : List β} {S X : Matrix α β}
  {n b k B : Rat} {G : List γ} {f : β → γ} {m : Nat}

structure SampleSize (n k B : Rat) (m : Nat) : Prop where
  pos : 0 < m
  small : 1000000000000*m*B*k ≤ n
  many : n*n*(1/2 : Rat)^m ≤ 1/2

theorem SampleSize.area (a : SampleSize n k B m) {r s : Nat}
    (c : (r : Rat) ≤ n) (d : (s : Rat) ≤ n) :
    ((r*s : Nat) : Rat)*(1/2 : Rat)^m ≤ 1/2 := by
  rw [Rat.natCast_mul]
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right
    (mul_mono Rat.natCast_nonneg Rat.natCast_nonneg c d) (Rat.pow_nonneg (by decide +kernel))) a.many

variable [DecidableEq α] [DecidableEq β] [DecidableEq γ]

omit [DecidableEq β] [DecidableEq γ] in
theorem Thin.light_columns (w : Thin I J S n b R E C L X k) :
    ∃ V : List β, 1000*(V.length : Rat) ≤ n ∧
      ∀ j ∈ C, j ∉ V → gram C (transpose (mm R (transpose (subM X S)) S)) j j ≤ 1000*(2*k*n) :=
  trim_columns (I := C) (A := mm R (transpose (subM X S)) S) w.dc w.pos
    (Rat.mul_nonneg (by have := w.kpos; grind) (Rat.le_of_lt w.pos))
    (by have := w.changes_right; grind)

theorem Thin.select_columns (w : Thin I J S n b R E C L X k) (q : Groups J G f B)
    (a : SampleSize n k B m) :
    ∃ (x : γ → Bool) (V : List β),
      250*((J.filter (fun j => x (f j))).length : Rat) ≤ n ∧ 1000*(V.length : Rat) ≤ n ∧
      ∀ i ∈ R, ∀ j ∈ C, j ∉ V →
        AbsLe (1000*sketch R C S (subM X S) f x i j - estimate R C S X i j) (n/8) := by
  obtain ⟨V,l,v⟩ := w.light_columns
  let T := C.filter fun j => decide (j ∉ V)
  let y (a : α × β) := columnTerms R S (subM X S) a.1 a.2
  let z (a : α × β) (g : γ) := total (slice C f g) (y a)
  have qc := q.restrict w.dc w.csub
  have p := w.pos
  have g : (R.length : Rat) ≤ n := by
    have := w.rsize; have : 0 ≤ (E.length : Rat) := Rat.natCast_nonneg; grind
  have u : (T.length : Rat) ≤ n := by
    have t : T.length ≤ C.length := List.length_filter_le _ _
    have := Rat.natCast_le_natCast.mpr t
    have := w.csize; have : 0 ≤ (L.length : Rat) := Rat.natCast_nonneg; grind
  have h (r : α × β) (hr : r ∈ pairs R T) :
      4*(m : Rat)*dot G (z r) (z r) ≤ n/8000*(n/8000) := by
    obtain ⟨hi,hj⟩ := mem_pairs.mp hr
    obtain ⟨hj,e⟩ := List.mem_filter.mp hj
    have d := v r.2 hj (of_decide_eq_true e)
    have t := qc.second w.dc (y r)
    change dot G (z r) (z r) ≤ B*dot C (y r) (y r) at t
    have j : dot C (y r) (y r) ≤ 1000*(2*k*n) :=
      (column_budget w.kept hi _ _).symm ▸ d
    have y₁ := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans t (Rat.mul_le_mul_of_nonneg_left j q.nn))
      (show 0 ≤ 4*(m : Rat) by have : 0 ≤ (m : Rat) := Rat.natCast_nonneg; grind)
    have := Rat.mul_le_mul_of_nonneg_right a.small (Rat.le_of_lt p)
    have := sq_nonneg n
    grind
  have j := columnCoin.choose q.uniq (pairs R T) z (fun g => ((slice J f g).length : Rat))
    (by decide +kernel) (by grind) a.pos h (by rw [length_pairs]; exact a.area g u)
    (fun _ _ => Rat.natCast_nonneg) (by rw [q.mass w.cols,w.col_size]; exact p)
  obtain ⟨x,o,r⟩ := j
  refine ⟨x,V,?_,l,?_⟩
  · rw [q.selected w.cols]
    rw [q.mass w.cols,w.col_size,show columnCoin.p = 1/1000 from rfl] at o
    grind
  intro i hi j hj e
  have ans := r (i,j) (mem_pairs.mpr ⟨hi,List.mem_filter.mpr ⟨hj,decide_eq_true e⟩⟩)
  unfold z y at ans
  rw [sketch_bias qc w.dc,show columnCoin.p = 1/1000 from rfl] at ans
  unfold AbsLe at ans ⊢
  grind

end FJ.MaxDet.Recovery
