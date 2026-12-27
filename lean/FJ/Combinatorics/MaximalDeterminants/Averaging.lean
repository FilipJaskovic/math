import FJ.Combinatorics.MaximalDeterminants.Score

/-!
A finite averaging argument. For a fixed number of coordinates and a fixed
mass, either a coordinate can be deleted or one more can be set exactly to
the mean. At eight or more equal weights a deletion is always possible.
-/

namespace FJ.MaxDet

variable {l t : List Rat} {s x y u B : Rat}

def offMean (l : List Rat) (s : Rat) :=
  l.countP (fun x => decide (x ≠ s / (l.length : Rat)))

def Envelope (s B : Rat) := 1 ≤ B ∧ ∀ k : Nat, 1 ≤ k → k ≤ 7 → level s k ≤ B

private theorem mean_sum (h : mass l = s) (p : 0 < l.length) :
    total l (fun _ => s / l.length) = total l id := by
  rw [total_const,Rat.mul_comm,Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr p))]
  exact h.symm

theorem straddle_mean (h : mass l = s) (p : 0 < l.length)
    (ne : ¬ ∀ x ∈ l, x = s / l.length) :
    ∃ (x y : Rat) (t : List Rat), l.Perm (x::y::t) ∧ x < s/l.length ∧ s/l.length < y := by
  have b := mean_sum h p
  let u := s / (l.length : Rat)
  have ex : ∃ x ∈ l, x < u := by
    apply Classical.byContradiction
    intro g
    have hh : ∀ i ∈ l, 0 ≤ i-u := by
      intro i hi
      have hn : ¬ i < u := fun a => g ⟨i,hi,a⟩
      grind
    have w : total l (fun i => i-u) = 0 := by
      rw [total_sub,show total l (fun _ => u) = total l id from b]
      exact Rat.sub_self
    apply ne
    intro i hi
    have q := (total_zero_iff hh).mp w i hi
    change i = u
    grind
  have ey : ∃ y ∈ l, u < y := by
    apply Classical.byContradiction
    intro g
    have hh : ∀ i ∈ l, 0 ≤ u-i := by
      intro i hi
      have hn : ¬ u < i := fun a => g ⟨i,hi,a⟩
      grind
    have w : total l (fun i => u-i) = 0 := by
      rw [total_sub,show total l (fun _ => u) = total l id from b]
      exact Rat.sub_self
    apply ne
    intro i hi
    have q := (total_zero_iff hh).mp w i hi
    change i = u
    grind
  obtain ⟨x,hx,a⟩ := ex
  obtain ⟨y,hy,b⟩ := ey
  have py : y ∈ l.erase x := (List.mem_erase_of_ne (show y ≠ x by grind)).mpr hy
  exact ⟨x,y,(l.erase x).erase y,(List.perm_cons_erase hx).trans
    (.cons x (List.perm_cons_erase py)),a,b⟩

theorem fewer_off_mean (pm : l.Perm (x::y::t)) (hu : u = s/l.length)
    (a : x < u) (b : u < y) : offMean (u::(x+y-u)::t) s < offMean l s := by
  have len := pm.length_eq
  have ne : x ≠ u := by grind
  have nf : y ≠ u := by grind
  unfold offMean
  rw [pm.countP_eq]
  rw [show (u::(x+y-u)::t).length = l.length from len.symm, ← hu]
  simp only [List.countP_cons,decide_eq_true_eq]
  simp [ne,nf]
  split <;> omega

theorem uniform_large (hs : 1 ≤ s) (k : Nat) (hk : 8 ≤ k) (v : Rat)
    (p : 0 < v) (hv : (k : Rat)*v = s) (t : List Rat) (ht : t.length+2 = k)
    (u : ∀ x ∈ t, x = v) : 1 ≤ 2*total t part := by
  have a : (8 : Rat) ≤ k := by
    simpa using Rat.natCast_le_natCast.mpr hk
  have c : (t.length : Rat) + 2 = k := by
    simpa using congrArg (fun n : Nat => (n : Rat)) ht
  have b := Rat.mul_le_mul_of_nonneg_right a (Rat.le_of_lt p)
  rw [total_congr (g := fun _ => part v) (fun x hx => congrArg part (u x hx)),total_const]
  apply Rat.le_of_mul_le_mul_right _ (factor_pos p)
  rw [Rat.one_mul, Rat.mul_assoc 2, Rat.mul_assoc, part, Rat.div_mul_cancel (Rat.ne_of_gt (factor_pos p))]
  have e : 2*((t.length : Rat)*v) = 2*((k : Rat)*v) - 4*v := by grind
  unfold factor
  grind

/-- At fixed mass it suffices to bound the scores of shorter lists and
the equal-weight scores for at most seven coordinates. -/
theorem full_mass (hs : 1 ≤ s) (env : Envelope s B) (l : List Rat) (pos : PositiveList l)
    (mass_s : mass l = s)
    (short : ∀ t : List Rat, t.length < l.length → PositiveList t → mass t = s → score t ≤ B) :
    score l ≤ B := by
  have p : 0 < l.length := by
    cases l with
    | nil => simp at mass_s; grind
    | cons => simp
  by_cases unif : ∀ x ∈ l, x = s / (l.length : Rat)
  · by_cases hk : l.length ≤ 7
    · rw [score_uniform pos s mass_s p unif]
      exact env.2 _ p hk
    match l with
    | [] => simp at hk
    | [_] => simp at hk
    | x::y::t =>
      let v := s / ((x::y::t).length : Rat)
      have ex : x = v := unif x (by simp)
      have hx := pos x (by simp)
      have hy := pos y (by simp)
      have vp : 0 < v := by rw [← ex]; exact hx
      have ve : ((x::y::t).length : Rat)*v = s := by
        unfold v
        rw [Rat.mul_comm,Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr p))]
      have b := uniform_large hs _ (show 8 ≤ (x::y::t).length by omega) v vp ve t rfl
        (fun i hi => unif i (by simp [hi]))
      have pt : PositiveList t := fun k h => pos k (by simp [h])
      refine Rat.le_trans (score_endpoint hx hy pt b) (short _ (by simp) ?_ ?_)
      · exact PositiveList.cons_iff.mpr ⟨by grind,pt⟩
      · simp only [mass_cons] at mass_s ⊢; grind
  obtain ⟨x,y,t,pm,a,b⟩ := straddle_mean mass_s p unif
  have len := pm.length_eq
  have q := pos.perm pm
  have hx := q x (by simp)
  have hy := q y (by simp)
  have pt : PositiveList t := fun k h => q k (by simp [h])
  have ms := (mass_perm pm).symm.trans mass_s
  rw [score_perm pm]
  by_cases cut : 1 ≤ 2*total t part
  · refine Rat.le_trans (score_endpoint hx hy pt cut) (short _ (by simp [len]) ?_ ?_)
    · exact PositiveList.cons_iff.mpr ⟨by grind,pt⟩
    · simp only [mass_cons] at ms ⊢; grind
  let u := s/(l.length : Rat)
  have less := fewer_off_mean pm (show u = s/l.length from rfl) a b
  have same : (u::(x+y-u)::t).length = l.length := len.symm
  have po : PositiveList (u::(x+y-u)::t) := by
    rw [PositiveList.cons_iff,PositiveList.cons_iff]
    unfold u; exact ⟨by grind,by grind,pt⟩
  have me : mass (u::(x+y-u)::t) = s := by simp only [mass_cons] at ms ⊢; grind
  have w := full_mass hs env _ po me (by rw [same]; exact short)
  exact Rat.le_trans (Rat.le_of_lt (score_balance hx hy pt (by grind) a b)) w
termination_by offMean l s

theorem score_bound (hs : 1 ≤ s) (env : Envelope s B) (l : List Rat) (pos : PositiveList l)
    (m : mass l ≤ s) : score l ≤ B := by
  have short : ∀ t : List Rat, t.length < l.length → PositiveList t → mass t ≤ s → score t ≤ B :=
    fun t _ p b => score_bound hs env t p b
  have full : ∀ u : List Rat, u.length = l.length → PositiveList u → mass u = s → score u ≤ B := by
    intro u e a b
    exact full_mass hs env u a b fun t ht pt mt => short t (by omega) pt (by rw [mt]; exact Rat.le_refl)
  rcases Rat.le_iff_lt_or_eq.mp m with lt|eq
  · match l with
    | [] => rw [score_nil]; exact env.1
    | x::t =>
      obtain ⟨hx,p⟩ := PositiveList.cons_iff.mp pos
      by_cases good : 4*total t part < 3
      · have ge : x < s - mass t := by rw [mass_cons] at lt; grind
        refine Rat.le_trans (Rat.le_of_lt (score_extend hx p good ge))
          (full _ rfl (PositiveList.cons_iff.mpr ⟨by grind,p⟩) ?_)
        rw [mass_cons]; grind
      match t with
      | [] => rw [total_nil] at good; grind
      | y::u =>
        obtain ⟨hy,q⟩ := PositiveList.cons_iff.mp p
        have f := part_lt hy
        rw [total_cons] at good
        have cut : 1 ≤ 2*total u part := by grind
        refine Rat.le_trans (score_endpoint hx hy q cut) (short _ (by simp)
          (PositiveList.cons_iff.mpr ⟨by grind,q⟩) ?_)
        simp only [mass_cons] at lt ⊢; grind
  · exact full l rfl pos eq
termination_by l.length

end FJ.MaxDet
