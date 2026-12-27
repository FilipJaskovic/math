import FJ.Combinatorics.MaximalDeterminants.Action

/-!
A rational substitute for the number of singular values above a threshold.
Count the minimum number of linear constraints needed to reduce the norm.
This provides both the rank perturbation estimate and a Frobenius bound.
-/

namespace FJ.MaxDet

variable {α β : Type} {I : List α} {J : List β} {A B : Matrix α β} {b : Rat}

theorem least_nat {P : Nat → Prop} (h : ∃ n, P n) : ∃ n, P n ∧ ∀ m, P m → n ≤ m := by
  obtain ⟨n,t⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases q : ∃ m, m < n ∧ P m
    · obtain ⟨m,l,r⟩ := q
      exact ih m l r
    · exact ⟨n,t,fun m p => Classical.byContradiction fun x => q ⟨m,by omega,p⟩⟩

def Restrains (I : List α) (J : List β) (A : Matrix α β) (b : Rat) (F : List (α → Rat)) :=
  ∀ x, Perp I F x → gain I J A x ≤ b * dot I x x

def Costs (I : List α) (J : List β) (A : Matrix α β) (b : Rat) (n : Nat) :=
  ∃ F, Restrains I J A b F ∧ F.length = n

noncomputable def excess (I : List α) (J : List β) (A : Matrix α β) (b : Rat) : Nat := by
  classical
  exact if h : ∃ n, Costs I J A b n then (least_nat h).choose else 0

theorem gain_zero {x : α → Rat} (h : dot I x x = 0) (J : List β) (A : Matrix α β) :
    gain I J A x = 0 := by
  have t := gain_bound I J A x
  have := gain_nonneg I J A x
  rw [h,Rat.mul_zero] at t; grind

theorem excess_spec [DecidableEq α] (d : I.Nodup) (J : List β) (A : Matrix α β) (b : Rat) :
    Costs I J A b (excess I J A b) := by
  have e : ∃ n, Costs I J A b n := by
    refine ⟨_,I.map δ,?_,rfl⟩
    intro x h
    have r : dot I x x = 0 := by
      apply dot_eq_zero
      intro i hi
      have t := h (δ i) (List.mem_map.mpr ⟨i,hi,rfl⟩)
      rwa [dot_comm,dot,total_δ d hi] at t
    rw [gain_zero r,r,Rat.mul_zero]; exact Rat.le_refl
  rw [excess,dif_pos e]
  exact (least_nat e).choose_spec.1

theorem Restrains.minimum {F : List (α → Rat)} (h : Restrains I J A b F) :
    excess I J A b ≤ F.length := by
  have c : Costs I J A b F.length := ⟨F,h,rfl⟩
  have e : ∃ n, Costs I J A b n := ⟨_,c⟩
  rw [excess,dif_pos e]
  exact (least_nat e).choose_spec.2 _ c

def AgreesOn (I : List α) (J : List β) (A B : Matrix α β) (F : List (α → Rat)) :=
  ∀ x, Perp I F x → ∀ j ∈ J, mv I (transpose A) x j = mv I (transpose B) x j

theorem AgreesOn.symm {F : List (α → Rat)} (h : AgreesOn I J A B F) :
    AgreesOn I J B A F := fun _ p _ hj => (h _ p _ hj).symm

theorem AgreesOn.excess_le [DecidableEq α] {F : List (α → Rat)}
    (h : AgreesOn I J A B F) (d : I.Nodup) (b : Rat) :
    excess I J A b ≤ excess I J B b + F.length := by
  obtain ⟨G,g,l⟩ := excess_spec d J B b
  have r : Restrains I J A b (G++F) := by
    intro x hx
    obtain ⟨u,v⟩ := perp_append.mp hx
    rw [gain,dot_congr (h x v) (h x v)]
    exact g x u
  simpa only [List.length_append,l] using r.minimum

theorem rank_one_agrees {x : α → Rat} {y : β → Rat}
    (h : ∀ i ∈ I, ∀ j ∈ J, A i j - B i j = x i * y j) :
    AgreesOn I J A B [x] := by
  intro z p j hj
  have e := (perp_cons.mp p).1
  have a : dot I (fun i => A i j - B i j) z = 0 := by
    rw [dot_congr (g := fun i => y j*x i) (fun i hi => by rw [h i hi j hj,Rat.mul_comm])
        (fun _ _ => rfl),dot_smul,dot_comm,e,Rat.mul_zero]
  rw [dot_sub I (fun i => A i j) (fun i => B i j)] at a
  change dot I (fun i => A i j) z = dot I (fun i => B i j) z
  grind

/-- Agreement away from a union of rows and columns. -/
theorem lines_agree [DecidableEq α] (d : I.Nodup) (R : List α) (C : List β)
    (h : ∀ i ∈ I, i ∉ R → ∀ j ∈ J, j ∉ C → A i j = B i j) :
    AgreesOn I J A B (R.map δ ++ C.map (transpose (subM A B))) := by
  intro z p j hj
  obtain ⟨u,v⟩ := perp_append.mp p
  by_cases a : j ∈ C
  · have t := v _ (List.mem_map.mpr ⟨j,a,rfl⟩)
    rw [dot_comm] at t
    change dot I (fun i => A i j - B i j) z = 0 at t
    rw [dot_sub I (fun i => A i j) (fun i => B i j)] at t
    change dot I (fun i => A i j) z = dot I (fun i => B i j) z
    grind
  apply total_congr
  intro i hi
  by_cases q : i ∈ R
  · have t := u (δ i) (List.mem_map.mpr ⟨i,q,rfl⟩)
    rw [dot_comm,dot,total_δ d hi] at t
    rw [t,Rat.mul_zero,Rat.mul_zero]
  simp only [transpose,h i hi q j hj a]

theorem excessive_frame (I : List α) (J : List β) (A : Matrix α β) (b : Rat)
    (m : Nat) (l : m ≤ excess I J A b) :
    ∃ F, Frame I F ∧ F.length = m ∧ ∀ x ∈ F, b * dot I x x < gain I J A x := by
  induction m with
  | zero => exact ⟨[],trivial,rfl,by simp⟩
  | succ m ih =>
    obtain ⟨F,f,s,p⟩ := ih (by omega)
    have n : ¬ Restrains I J A b F := by
      intro e
      have := e.minimum
      omega
    unfold Restrains at n
    obtain ⟨x,u⟩ := Classical.byContradiction (p := ∃ x, Perp I F x ∧ ¬gain I J A x ≤ b * dot I x x)
      (fun r => n (fun x hx => Classical.byContradiction fun c => r ⟨x,hx,c⟩))
    have z : 0 < dot I x x := by
      have := dot_nonneg I x
      by_cases a : dot I x x = 0
      · have := gain_zero a J A
        exact False.elim (u.2 (by rw [a,this,Rat.mul_zero]; exact Rat.le_refl))
      grind
    refine ⟨x::F,?_,by simp [s],List.forall_mem_cons.mpr ⟨by grind,p⟩⟩
    rw [Frame]; exact ⟨z,u.1,f⟩

theorem excess_error [DecidableEq α] (d : I.Nodup) (J : List β) (A : Matrix α β)
    (D : α → Rat) {v u : Rat} (q : ∀ i ∈ I, D i ≤ v) (hu : 0 ≤ u) :
    (excess I J A (v+u) : Rat)*(u*u) ≤ gramError I J A D := by
  let E := subM (gram J A) (diag D)
  obtain ⟨F,f,l,p⟩ := excessive_frame I J A (v+u) _ (Nat.le_refl _)
  rw [← l,← total_const]
  change _ ≤ energy I I E
  rw [energy_transpose]
  refine Rat.le_trans ?_ (f.matrix_bessel I (transpose E))
  apply total_mono
  intro x hx
  have a := f.pos x hx
  have r : form I (diag D) x ≤ v * dot I x x := by
    rw [form_diag d,dot,← mul_total]
    exact total_mono fun i hi => Rat.mul_le_mul_of_nonneg_right (q i hi) (sq_nonneg _)
  have t := p x hx
  have s : u * dot I x x ≤ form I E x := by
    rw [show E = subM (gram J A) (diag D) from rfl,form_sub,form_gram]
    grind
  have y := Rat.mul_nonneg hu (Rat.le_of_lt a)
  have c : form I E x * form I E x ≤ gain I I (transpose E) x * dot I x x :=
    cauchy_dot I (mv I E x) x
  have m := Rat.le_trans (mul_mono y y s s) c
  have e : (u*u)*dot I x x ≤ gain I I (transpose E) x :=
    Rat.le_of_mul_le_mul_right (by rw [show u*u*dot I x x*dot I x x =
      u*dot I x x*(u*dot I x x) by grind]; exact m) a
  apply Rat.le_of_mul_le_mul_right _ a
  rw [Rat.div_mul_cancel (Rat.ne_of_gt a)]; exact e

end FJ.MaxDet
