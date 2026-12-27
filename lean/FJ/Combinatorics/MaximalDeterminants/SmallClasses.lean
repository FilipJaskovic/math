import FJ.Combinatorics.MaximalDeterminants.Compression

/-! The two nontrivial Gram inequalities with at most two product classes. -/

namespace FJ.MaxDet

variable {α : Type} [DecidableEq α] {C : Matrix α α} {w : α → Rat}
  {I : List α} {a : Rat}

theorem one_class (s : Symmetric C) (h : Valid w C I) (ha : 0 ≤ a)
    (d : ∀ i ∈ I, C i i = a)
    (b : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Large C a i j) :
    weighted w C I ≤ 1 + total I w * a := by
  obtain ⟨J,z,sub,v,r,t,g⟩ := reduce_support s h d
  have e : weighted z C J = 1 + total J z * a := by
    match J with
    | [] => simp [weighted,Rat.add_zero]
    | [i] =>
      rw [weighted_single C (v.positive i (by simp)),d i (sub (by simp))]
      simp [Rat.add_zero]
    | i::j::l =>
      have ne : i ≠ j := by have := v.distinct; simp at this; grind
      exact False.elim (r i (by simp) j (by simp) ne
        (b i (sub (by simp)) j (sub (by simp)) ne))
  rw [e] at g
  exact Rat.le_trans g (Rat.add_le_add_left.mpr (Rat.mul_le_mul_of_nonneg_right t ha))

theorem one_class_eq (s : Symmetric C) (h : Valid w C I) (ha : 0 ≤ a)
    (d : ∀ i ∈ I, C i i = a)
    (b : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Large C a i j)
    (eq : weighted w C I = 1 + total I w * a) :
    ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Twin C a I i j := by
  intro i hi j hj ne
  obtain ⟨J,z,u,_,v,t,g,f⟩ := compress_pair s h hi hj ne (d i hi) (d j hj) (b i hi j hj ne)
  have e := one_class s v ha (fun k hk => d k (u hk))
    (fun k hk l hl p => b k (u hk) l (u hl) p)
  have := Rat.mul_le_mul_of_nonneg_right t ha
  exact f (by grind)

theorem two_square {x y t : Rat} (hx : 0 < x) (hy : 0 < y) :
    (1+x*2)*(1+y*2)-x*y*(t*t) ≤ (1+(x+y))^2 ∧
    ((1+x*2)*(1+y*2)-x*y*(t*t) = (1+(x+y))^2 → x = y ∧ t = 0) := by
  have e : (1+(x+y))^2 - ((1+x*2)*(1+y*2)-x*y*(t*t)) =
      (x-y)*(x-y) + x*y*(t*t) := by grind
  have h := sq_nonneg (x-y)
  have p := Rat.mul_nonneg (Rat.le_of_lt (Rat.mul_pos hx hy)) (sq_nonneg t)
  refine ⟨by grind,fun g => ?_⟩
  have a : (x-y)*(x-y) = 0 := by grind
  have b : x*y*(t*t) = 0 := by grind
  have c := Rat.mul_eq_zero.mp a
  have z := Rat.mul_eq_zero.mp ((Rat.mul_eq_zero.mp b).resolve_left (Rat.ne_of_gt (Rat.mul_pos hx hy)))
  grind

theorem two_reduced (s : Symmetric C) (h : Valid w C I) (d : ∀ i ∈ I, C i i = 2)
    (c : α → Bool) (diff : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → c i ≠ c j) :
    weighted w C I ≤ (1 + total I w)^2 := by
  match I with
  | [] => simp [weighted,Rat.add_zero]; grind
  | [i] =>
    rw [weighted_single C (h.positive i (by simp)),d i (by simp)]
    simp only [total_cons,total_nil,Rat.add_zero]
    have t := sq_nonneg (w i)
    rw [show (1+w i)^2 = 1+w i*2+w i*w i by grind]
    grind
  | [i,j] =>
    have ne : i ≠ j := by simpa using h.distinct
    have x := h.positive i (by simp)
    have y := h.positive j (by simp)
    rw [weighted_pair s ne x y,d i (by simp),d j (by simp)]
    simp only [total_cons,total_nil,Rat.add_zero]
    exact (two_square x y).1
  | i::j::k::l =>
    have hn := h.distinct
    simp at hn
    have a := diff i (by simp) j (by simp) (by grind)
    have b := diff i (by simp) k (by simp) (by grind)
    have g := diff j (by simp) k (by simp) (by grind)
    cases e : c i <;> cases f : c j <;> cases t : c k <;> grind

theorem sq_mono {x y : Rat} (hx : 0 ≤ x) (h : x ≤ y) : x^2 ≤ y^2 := by
  rw [Rat.pow_succ, Rat.pow_succ (q := y),Rat.pow_one,Rat.pow_one]
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h hx)
    (Rat.mul_le_mul_of_nonneg_right h (Rat.le_trans hx h))

theorem two_classes (s : Symmetric C) (h : Valid w C I) (d : ∀ i ∈ I, C i i = 2)
    (c : α → Bool) (b : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → c i = c j → Large C 2 i j) :
    weighted w C I ≤ (1 + total I w)^2 := by
  obtain ⟨J,z,sub,v,r,t,g⟩ := reduce_support s h d
  have e := two_reduced s v (fun k hk => d k (sub hk)) c
    (fun i hi j hj ne eq => r i hi j hj ne (b i (sub hi) j (sub hj) ne eq))
  have p := total_nonneg (fun i hi => Rat.le_of_lt (v.positive i hi))
  exact Rat.le_trans (Rat.le_trans g e) (sq_mono (by grind) (by grind))

theorem residual_det (A : Matrix α α) (R : Rat) (hR : 0 < R) (I : List α) :
    det A I = R ^ I.length *
      weighted (fun _ => R⁻¹) (fun i j => A i j - R * δ i j) I := by
  rw [weighted_eq (fun _ _ => Rat.inv_pos.mpr hR)]
  unfold det
  rw [← scale_const]
  apply minor_congr
  intro i _ j _
  have := Rat.mul_inv_cancel _ (Rat.ne_of_gt hR)
  grind

theorem valid_residual {A : Matrix α α} {R : Rat} (hR : 0 < R) (d : I.Nodup)
    (pd : PD A I) :
    Valid (fun _ => R⁻¹) (fun i j => A i j - R * δ i j) I := by
  refine ⟨d,fun _ _ => Rat.inv_pos.mpr hR,pd.congr ?_⟩
  intro i _ j _
  simp only [shifted,Rat.inv_inv]
  grind

end FJ.MaxDet
