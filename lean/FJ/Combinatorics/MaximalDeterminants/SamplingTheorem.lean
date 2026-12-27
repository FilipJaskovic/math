import FJ.Combinatorics.MaximalDeterminants.RowSignal

/-! A single mask and one list of batches recover the entire rectangle
of changes, except for at most 3n/1000 rows and 3n/1000 columns. -/

namespace FJ.MaxDet.Recovery

variable {α β γ : Type} {I R E : List α} {J C L : List β} {S X : Matrix α β}
  {n b k B : Rat} {G : List γ} {f : β → γ} {h a : Nat}
  [DecidableEq α] [DecidableEq β] [DecidableEq γ]

theorem Thin.samples (w : Thin I J S n b R E C L X k) (q : Groups J G f B)
    (m : SampleSize n k B h) (s : 2000000000000*k ≤ a) :
    ∃ (x : γ → Bool) (D : List (List α)) (U : List α) (V : List β),
      250*((J.filter (fun j => x (f j))).length : Rat) ≤ n ∧
      D.length = h ∧ (∀ l ∈ D, l.length = a ∧ l ⊆ R) ∧
      total D (fun l => total l (fun i => gram C (subM X S) i i)) ≤ 8*h*a*k ∧
      1000*(U.length : Rat) ≤ 3*n ∧ 1000*(V.length : Rat) ≤ 3*n ∧
      ∀ i ∈ R, i ∉ U → ∀ j ∈ C, j ∉ V →
        decoded (a*n) D (signal C S (subM X S) f x R.length i j) = subM X S i j := by
  obtain ⟨U₁,V₁,mu,mv,e⟩ := w.local_accuracy
  obtain ⟨x,V₂,xf,cv,y⟩ := w.select_columns q m
  obtain ⟨U₂,ru,r⟩ := w.light_rows f x s
  let U := U₁++U₂
  let V := V₁++V₂
  let A := R.filter fun i => decide (i ∉ U)
  let T := C.filter fun j => decide (j ∉ V)
  let F := subM X S
  let Y (p : α × β) := signal C S F f x R.length p.1 p.2
  let P := Draw.uniform R w.row_pos
  have b (z : α × β) (hz : z ∈ pairs A T) :
      z.1 ∈ R ∧ z.1 ∉ U₁ ∧ z.1 ∉ U₂ ∧ z.2 ∈ C ∧ z.2 ∉ V₁ ∧ z.2 ∉ V₂ := by
    simpa [A,T,U,V,and_assoc] using hz
  have d (z : α × β) (hz : z ∈ pairs A T) : AbsLe (P.avg (Y z)+n*F z.1 z.2) (n/4) := by
    obtain ⟨u,i,_,v,j,_⟩ := b z hz
    have t := (e _ u i _ v j).add (y _ u _ v (b z hz).2.2.2.2.2)
    unfold P Y F
    rw [signal_mean]
    unfold AbsLe at t ⊢
    grind
  have g : 0 < (a : Rat) := by have := w.kpos; grind
  have t : (A.length : Rat) ≤ n := by
    have := Rat.natCast_le_natCast.mpr (show A.length ≤ R.length from List.length_filter_le _ _)
    have := w.rsize; have : 0 ≤ (E.length : Rat) := Rat.natCast_nonneg; grind
  have t' : (T.length : Rat) ≤ n := by
    have := Rat.natCast_le_natCast.mpr (show T.length ≤ C.length from List.length_filter_le _ _)
    have := w.csize; have : 0 ≤ (L.length : Rat) := Rat.natCast_nonneg; grind
  obtain ⟨D,l,hD,cD,aD⟩ := sample_targets (pairs A T) P Y (flat F) (b := 2*k)
    (fun i => gram C F i i) w.pos (Rat.natCast_pos.mp g) m.pos (by have := w.kpos; grind)
    w.row_budget (fun _ _ => dot_nonneg _ _) d (by
      intro z hz
      obtain ⟨i,_,u,j,_⟩ := b z hz
      exact r _ i u _ j) (by
      intro z hz
      obtain ⟨i,_,_,j,_⟩ := b z hz
      exact (w.integral _ i _ j).sub (w.kept _ i _ j).integral)
    (by rw [length_pairs]; exact m.area t t')
  refine ⟨x,D,U,V,xf,l,fun l hl => ⟨(hD l hl).1,fun _ e => (hD l hl).2 _ e⟩,?_,?_,?_,?_⟩
  · rw [show 8*(h : Rat)*a*k = 4*(h : Rat)*a*(2*k) by grind]; exact cD
  · unfold U; rw [List.length_append,Rat.natCast_add]; grind
  · unfold V; rw [List.length_append,Rat.natCast_add]; grind
  intro i hi u j hj v
  exact aD (i,j) (by simp [A,T,hi,u,hj,v])

end FJ.MaxDet.Recovery
