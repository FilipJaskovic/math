import FJ.Combinatorics.MaximalDeterminants.Transfer

/-! Finite support reduction for weighted Gram determinants. -/

namespace FJ.MaxDet

variable {α : Type}

def Reduced (C : Matrix α α) (a : Rat) (I : List α) :=
  ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ¬ Large C a i j

theorem pair_last {I : List α} {i j : α} (hi : i ∈ I) (hj : j ∈ I) (ne : i ≠ j) :
    ∃ P, I.Perm (P ++ [i,j]) := by
  classical
  have p := List.perm_cons_erase hi
  have q := List.perm_cons_erase ((List.mem_erase_of_ne (Ne.symm ne)).mpr hj)
  refine ⟨(I.erase i).erase j,(p.trans (.cons i q)).trans ?_⟩
  exact List.perm_append_comm (l₁ := [i,j]) (l₂ := _)

variable [DecidableEq α]

structure Valid (w : α → Rat) (C : Matrix α α) (I : List α) : Prop where
  distinct : I.Nodup
  positive : ∀ i ∈ I, 0 < w i
  pd : PD (shifted w C) I

variable {C : Matrix α α} {w : α → Rat} {I P : List α} {a : Rat}

theorem Valid.perm (h : Valid w C I) (s : Symmetric C) (p : I.Perm P) : Valid w C P :=
  ⟨p.nodup h.distinct, fun k hk => h.positive k (p.mem_iff.mpr hk), h.pd.perm (s.shifted _) p⟩

theorem Valid.prefix (h : Valid w C (P ++ I)) : Valid w C P :=
  ⟨(List.nodup_append.mp h.distinct).1,
   fun k hk => h.positive k (List.mem_append_left _ hk), h.pd.append_left⟩

theorem endpoint (h : Valid w C P) {i : α} (hi : i ∉ P) {x : Rat} (hx : 0 < x)
    (u : 0 ≤ sweep w C P i i) :
    ∃ z, Valid z C (P ++ [i]) ∧ total (P ++ [i]) z = total P w + x ∧
      weighted z C (P ++ [i]) = weighted w C P * (1 + x * sweep w C P i i) := by
  let z := fun k => if i = k then x else w k
  have zi : z i = x := if_pos rfl
  have eq : ∀ k ∈ P, w k = z k := fun k hk => (if_neg (by grind)).symm
  have d : (P ++ [i]).Nodup := by simp [List.nodup_append,h.distinct]; grind
  have p := shifted_congr eq h.pd
  have q : PD (shifted z C) (P ++ [i]) := by
    rw [pd_sweep d p,← sweep_congr eq,pd_cons,shifted_self,zi]
    have := Rat.inv_pos.mpr hx
    exact ⟨by grind,trivial⟩
  refine ⟨z,⟨d, ?_,q⟩, ?_, ?_⟩
  · intro k hk
    rcases List.mem_append.mp hk with b|b
    · rw [← eq k b]; exact h.positive k b
    · simp at b; rw [b,zi]; exact hx
  · rw [total_append,total_cons,total_nil,zi,Rat.add_zero,total_congr eq]
  · rw [weighted_sweep d q,← weighted_congr eq,← sweep_congr eq,
      weighted_single _ (show 0 < z i by rw [zi]; exact hx),zi]

private theorem choose_endpoint (h : Valid w C P) {i j : α} (hi : i ∉ P) (hj : j ∉ P)
    {x : Rat} (hx : 0 < x) :
    ∃ (m : Rat) (J : List α) (z : α → Rat),
      0 ≤ m ∧ sweep w C P i i ≤ m ∧ sweep w C P j j ≤ m ∧
      J ⊆ P ++ [i,j] ∧ J.length < (P ++ [i,j]).length ∧
      Valid z C J ∧ total J z ≤ total P w + x ∧
      weighted z C J = weighted w C P * (1 + x*m) := by
  by_cases a : 0 ≤ sweep w C P i i ∧ sweep w C P j j ≤ sweep w C P i i
  · obtain ⟨z,v,t,b⟩ := endpoint h hi hx a.1
    exact ⟨_,_,_,a.1,Rat.le_refl,a.2,by grind,by simp,v,by rw [t]; exact Rat.le_refl,b⟩
  by_cases b : 0 ≤ sweep w C P j j
  · obtain ⟨z,v,t,e⟩ := endpoint h hj hx b
    exact ⟨_,_,_,b,by grind,Rat.le_refl,by grind,by simp,v,by rw [t]; exact Rat.le_refl,e⟩
  exact ⟨0,P,w,Rat.le_refl,by grind,by grind,by grind,by simp,h,by grind,
    by simp [Rat.add_zero]⟩

/-- Compress any given large pair. The trace budget can only decrease.
If the determinant stays the same, this pair consists of signed twins. -/
theorem compress_pair (s : Symmetric C) (h : Valid w C I)
    {i j : α} (hi : i ∈ I) (hj : j ∈ I) (ne : i ≠ j)
    (di : C i i = a) (dj : C j j = a) (bad : Large C a i j) :
    ∃ (J : List α) (z : α → Rat), J ⊆ I ∧ J.length < I.length ∧ Valid z C J ∧
      total J z ≤ total I w ∧ weighted w C I ≤ weighted z C J ∧
      (weighted w C I = weighted z C J → Twin C a I i j) := by
  obtain ⟨P,pm⟩ := pair_last hi hj ne
  have hp := h.perm s pm
  have hn := (List.nodup_append.mp hp.distinct).2.2
  have ip : i ∉ P := fun t => hn i t i (by simp) rfl
  have jp : j ∉ P := fun t => hn j t j (by simp) rfl
  have pos : 0 < w i + w j := by
    have := h.positive i hi
    have := h.positive j hj
    grind
  obtain ⟨m,J,z,hm,hu,hv,sub,len,v,t,e⟩ := choose_endpoint hp.prefix ip jp pos
  obtain ⟨le,tie⟩ := merge_bound s hp.distinct hp.positive hp.pd di dj bad hm hu hv
  refine ⟨J,z,fun _ hk => pm.mem_iff.mpr (sub hk),by rw [pm.length_eq]; exact len,v,?_,?_,?_⟩
  · rw [total_perm pm,total_append,total_cons,total_cons,total_nil,Rat.add_zero]
    exact t
  · rw [weighted_perm pm,e]; exact le
  · rw [weighted_perm pm,e]
    intro eq
    obtain ⟨r,rr,g,f⟩ := tie eq
    exact ⟨r,rr,g,fun k hk => f k (pm.mem_iff.mp hk)⟩

theorem reduce_support {I : List α} {w : α → Rat} (s : Symmetric C) (h : Valid w C I) (d : ∀ i ∈ I, C i i = a) :
    ∃ (J : List α) (z : α → Rat), J ⊆ I ∧ Valid z C J ∧ Reduced C a J ∧
      total J z ≤ total I w ∧ weighted w C I ≤ weighted z C J := by
  by_cases r : Reduced C a I
  · exact ⟨I,w,List.Subset.refl I,h,r,Rat.le_refl,Rat.le_refl⟩
  unfold Reduced at r
  have ex : ∃ i ∈ I, ∃ j ∈ I, i ≠ j ∧ Large C a i j := by
    apply Classical.byContradiction
    intro n
    exact r fun i hi j hj ne b => n ⟨i,hi,j,hj,ne,b⟩
  obtain ⟨i,hi,j,hj,ne,b⟩ := ex
  obtain ⟨K,y,u,len,v,t,g,_⟩ := compress_pair s h hi hj ne (d i hi) (d j hj) b
  obtain ⟨J,z,l,hz,rz,tz,gz⟩ := reduce_support s v (fun k hk => d k (u hk))
  exact ⟨J,z,fun _ hk => u (l hk),hz,rz,Rat.le_trans tz t,Rat.le_trans g gz⟩
termination_by I.length

end FJ.MaxDet
