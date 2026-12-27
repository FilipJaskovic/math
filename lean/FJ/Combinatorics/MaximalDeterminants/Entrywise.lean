import FJ.Combinatorics.MaximalDeterminants.EnvelopeStep

/-! A trace estimate without spectral theory. The entrywise majorant
can be any nonnegative rank-one matrix of trace less than one. -/

namespace FJ.MaxDet

variable {α : Type} {I : List α} {E : Matrix α α} {u v : α → Rat} {i : α}

def reduced (E : Matrix α α) (i : α) : Matrix α α :=
  fun j k => E j k - E j i * E i k / (1 + E i i)

theorem reduce_bound
    (h : ∀ j ∈ i::I, ∀ k ∈ i::I, AbsLe (E j k) (u j*v k))
    (l : u i*v i < 1) :
    ∀ j ∈ I, ∀ k ∈ I, AbsLe (reduced E i j k) ((u j/(1-u i*v i))*v k) := by
  intro j hj k hk
  have t := h i (by simp) i (by simp)
  have f := (h j (by simp [hj]) i (by simp)).mul (h i (by simp) k (by simp [hk]))
  rw [show (u j*v i)*(u i*v k) = (u j*v k)*(u i*v i) by grind] at f
  rw [show u j/(1-u i*v i)*v k = u j*v k/(1-u i*v i) by grind]
  exact envelope_update t.nonneg l (by have := t.1; grind)
    (h j (by simp [hj]) k (by simp [hk])) f

theorem reduce_trace
    (h : ∀ j ∈ i::I, ∀ k ∈ i::I, AbsLe (E j k) (u j*v k))
    (l : u i*v i < 1) :
    AbsLe ((1+E i i)*(1+tr I (reduced E i))-(1+tr (i::I) E))
      (2*(u i*v i)*dot I u v) := by
  have t := (h i (by simp) i (by simp)).1
  have p : 0 < 1+E i i := by grind
  have f (j : α) (hj : j ∈ I) :
      AbsLe ((1+E i i)*reduced E i j j - E j j) (2*(u i*v i)*(u j*v j)) := by
    have g := ((h i (by simp) i (by simp)).mul (h j (by simp [hj]) j (by simp [hj]))).sub
      ((h j (by simp [hj]) i (by simp)).mul (h i (by simp) j (by simp [hj])))
    rw [show (1+E i i)*reduced E i j j - E j j = E i i*E j j-E j i*E i j by unfold reduced; grind,
      show 2*(u i*v i)*(u j*v j) = u i*v i*(u j*v j)+u j*v i*(u i*v j) by grind]
    exact g
  have g := AbsLe.total f
  rw [total_sub,mul_total,mul_total] at g
  rw [tr,tr,total_cons,show (1+E i i)*(1+total I (fun j => reduced E i j j)) -
      (1+(E i i+total I (fun j => E j j))) =
      (1+E i i)*total I (fun j => reduced E i j j)-total I (fun j => E j j) by grind]
  exact g

variable [DecidableEq α]

theorem reduce_det (d : i ∉ I) (p : 0 < 1+E i i) :
    det (addId E) (i::I) = (1+E i i)*det (addId (reduced E i)) I := by
  have g : addId E i i = 1+E i i := by simp [addId, addM]
  rw [det,pivot _ _ _ _ _ (by rw [g]; exact Rat.ne_of_gt p),g]
  apply congrArg ((1+E i i) * ·)
  apply minor_congr
  intro j hj k hk
  rw [schur,g,addId,addId,addM,addM,addM,addM,δ_zero (show j ≠ i by grind),
    δ_zero (show i ≠ k by grind),reduced]
  grind

theorem determinant_envelope (d : I.Nodup)
    (h : ∀ j ∈ I, ∀ k ∈ I, AbsLe (E j k) (u j*v k)) (l : dot I u v < 1) :
    1-dot I u v ≤ det (addId E) I ∧
    AbsLe (det (addId E) I - (1+tr I E)) (detRemainder (dot I u v)) := by
  induction I generalizing E u with
  | nil => simp [dot,tr,AbsLe,detRemainder]; grind
  | cons i I ih =>
    obtain ⟨ni,d⟩ := List.nodup_cons.mp d
    have g : 0 ≤ dot I u v := total_nonneg fun j hj => (h j (by simp [hj]) j (by simp [hj])).nonneg
    change u i*v i+dot I u v < 1 at l
    have q := h i (by simp) i (by simp)
    obtain ⟨a,b⟩ := residual_pos g l
    have w : u i*v i < 1 := by grind
    have le := q.1
    have p : 0 < 1+E i i := by grind
    have f : dot I (fun j => u j/(1-u i*v i)) v = dot I u v/(1-u i*v i) := by
      unfold dot
      simp only [Rat.div_def]
      rw [← total_mul]
      exact total_congr fun _ _ => by grind
    obtain ⟨r,t⟩ := ih d (reduce_bound h w) (by rwa [f])
    rw [f] at r t
    rw [reduce_det ni p]
    change 1-(u i*v i+dot I u v) ≤ _ ∧ AbsLe _ (detRemainder (u i*v i+dot I u v))
    refine ⟨Rat.le_trans (residual_bound g l (by grind))
      (Rat.mul_le_mul_of_nonneg_left r (Rat.le_of_lt p)),?_⟩
    exact envelope_remainder l g q t (reduce_trace h w)

end FJ.MaxDet
