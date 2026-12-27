import FJ.Combinatorics.MaximalDeterminants.Observed

/-! A universal finite family of predictions for all restrictions at once. -/

namespace FJ.MaxDet.Recovery

variable {α β γ : Type} {I R E : List α} {J C L : List β} {S X : Matrix α β}
  {n b k B : Rat} {G : List γ} {f : β → γ} {h a M : Nat}
  [DecidableEq α] [DecidableEq β] [DecidableEq γ]

theorem Thin.guess (w : Thin I J S n b R E C L X k) (q : Groups J G f B)
    (m : SampleSize n k B h) (s : 2000000000000*k ≤ a) (pay : 8*h*a*k ≤ M) :
    ∃ y ∈ admissible I J G f a h M, ∃ (U : List α) (V : List β),
      1000*(U.length : Rat) ≤ 3*n ∧ 1000*(V.length : Rat) ≤ 3*n ∧
      ∀ i ∈ R, i ∉ U → ∀ j ∈ C, j ∉ V →
        y.predict J f n a S i j = subM X S i j := by
  obtain ⟨x,D,U,V,u,l,t,v,g,r,bias⟩ := w.samples q m s
  let F := subM X S
  let y := pack R C G D x F M
  refine ⟨y,?_,U,V,g,r,?_⟩
  · have rows (i : α) (hi : i ∈ D.flatten) : i ∈ R := by
      obtain ⟨d,hd,z⟩ := List.mem_flatten.mp hi
      exact (t d hd).2 z
    have cap : dot (pairs D.flatten C) (flat F) (flat F) ≤ (M : Rat) := by
      rw [dot,total_pairs,total_flatten]
      exact Rat.le_trans v pay
    have z : ∀ p ∈ pairs D.flatten C, Integral (flat F p) := by
      intro p hp
      obtain ⟨i,j⟩ := mem_pairs.mp hp
      exact (w.integral _ (rows _ i) _ j).sub (w.kept _ (rows _ i) _ j).integral
    have sub : pairs D.flatten C ⊆ pairs I J := by
      intro p hp
      obtain ⟨i,j⟩ := mem_pairs.mp hp
      exact mem_pairs.mpr ⟨w.rsub (rows _ i),w.csub j⟩
    refine List.mem_filter.mpr ⟨mem_messages.mpr ⟨subset_length w.rsub w.dr,filter_mem _ _,
      mem_words.mpr ⟨l,?_⟩,sparse_word z cap sub⟩,decide_eq_true ?_⟩
    · intro d hd
      exact mem_words.mpr ⟨(t d hd).1,List.Subset.trans (t d hd).2 w.rsub⟩
    unfold y
    rw [pack_columns R C D x F M q]
    exact Rat.natCast_le_natCast.mp (by rw [Rat.natCast_mul,Rat.natCast_ofNat,w.row_size]; exact u)
  intro i hi hu j hj hv
  rw [show y = pack R C G D x F M from rfl,pack_predict w.cols w.dc w.csub q]
  exact bias i hi hu j hj hv

end FJ.MaxDet.Recovery
