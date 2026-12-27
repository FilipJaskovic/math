import FJ.Combinatorics.MaximalDeterminants.Conference

/-! The sign core A and the rectangular factor F in the regular design. -/

namespace FJ.MaxDet.Design

variable {α : Type} [DecidableEq α] {I : List α} {B : Matrix α α}

def signCore (B : Matrix α α) : Matrix α α := fun i j => B i j-δ i j

def rect (B : Matrix α α) : Matrix (Option α) α
  | none, _ => 1
  | some i, j => signCore B i j

theorem skew_diag (h : SkewCore I B) {i : α} (hi : i ∈ I) : B i i = 0 := by
  have := h.skew i hi i hi; grind

theorem skew_column (h : SkewCore I B) {j : α} (hj : j ∈ I) :
    total I (fun i => B i j) = 0 := by
  rw [total_congr (fun i hi => h.skew i hi j hj),total_minus,h.null j hj]; grind

theorem skew_column_gram (h : SkewCore I B) {j k : α} (hj : j ∈ I) (hk : k ∈ I) :
    total I (fun i => B i j*B i k) = I.length*δ j k-1 := by
  refine Eq.trans ?_ (h.gramEq _ hj _ hk)
  apply total_congr
  intro i hi
  unfold transpose
  rw [h.skew i hi j hj,h.skew i hi k hk]; grind

theorem core_signs (h : SkewCore I B) : Signs (signCore B) I I := by
  intro i hi j hj
  unfold signCore
  by_cases e : i = j
  · subst j; rw [skew_diag h hi,δ_self]; exact .inr (by grind)
  rw [δ_zero e,show B i j-0 = B i j by grind]; exact h.off i hi j hj e

theorem rect_signs (h : SkewCore I B) : Signs (rect B) (extend I) I := by
  intro i hi j hj
  cases i
  · exact .inl rfl
  · exact core_signs h _ (vertex_mem.mp hi) j hj

theorem core_rows (h : SkewCore I B) (d : I.Nodup) {i : α} (hi : i ∈ I) :
    total I (signCore B i) = -1 := by
  unfold signCore; rw [total_sub,h.null i hi,delta_total d hi]; grind

theorem core_columns (h : SkewCore I B) (d : I.Nodup) {j : α} (hj : j ∈ I) :
    total I (fun i => signCore B i j) = -1 := by
  unfold signCore; rw [total_sub,skew_column h hj,sum_delta d hj]; grind

private theorem dot_change (d : I.Nodup) {i j : α} (hi : i ∈ I) (hj : j ∈ I)
    (u v : α → Rat) :
    total I (fun k => (u k-δ i k)*(v k-δ j k)) =
    total I (fun k => u k*v k)-v i-u j+δ i j := by
  rw [total_congr (g := fun k => u k*v k-δ i k*v k-δ j k*u k+δ i k*δ j k)
    (fun _ _ => by grind),total_add,total_sub,total_sub,total_δ d hi v,total_δ d hj u,
    total_δ d hi (δ j),δ_symm j i]

theorem core_gram (h : SkewCore I B) (d : I.Nodup) {i j : α} (hi : i ∈ I) (hj : j ∈ I) :
    gram I (signCore B) i j = ((I.length : Rat)+1)*δ i j-1 := by
  unfold gram mm transpose signCore
  rw [dot_change d hi hj (B i) (B j)]
  have t := h.gramEq _ hi _ hj
  unfold gram mm transpose at t
  rw [t,h.skew i hi j hj]; grind

theorem core_dual (h : SkewCore I B) (d : I.Nodup) {i j : α} (hi : i ∈ I) (hj : j ∈ I) :
    total I (fun k => signCore B k i * signCore B k j) = ((I.length : Rat)+1)*δ i j-1 := by
  rw [total_congr (g := fun k => (B k i-δ i k)*(B k j-δ j k)) (fun k _ => by
    unfold signCore; rw [δ_symm k i,δ_symm k j])]
  rw [dot_change d hi hj (fun k => B k i) (fun k => B k j),skew_column_gram h hi hj]
  have := h.skew i hi j hj; grind

theorem rect_gram (h : SkewCore I B) (d : I.Nodup) {x y : Option α}
    (hx : x ∈ extend I) (hy : y ∈ extend I) :
    gram I (rect B) x y = ((I.length : Rat)+1)*δ x y-1 := by
  cases x <;> cases y <;> try simp only [vertex_mem] at hx hy
  · simp only [gram,mm,transpose,rect,total_const,δ_self]; grind
  · rw [gram,mm]
    simp only [transpose,rect,Rat.one_mul]
    rw [core_rows h d hy,δ_zero (by simp)]; grind
  · rw [gram,mm]
    simp only [transpose,rect,Rat.mul_one]
    rw [core_rows h d hx,δ_zero (by simp)]; grind
  · refine Eq.trans (core_gram h d hx hy) ?_
    simp [δ]

theorem rect_columns (h : SkewCore I B) (d : I.Nodup) :
    Orthogonal I (extend I) (transpose (rect B)) ((I.length : Rat)+1) := by
  intro i hi j hj
  rw [gram,mm,total_extend]
  simp only [rect,transpose]
  rw [core_dual h d hi hj]; grind

end FJ.MaxDet.Design
