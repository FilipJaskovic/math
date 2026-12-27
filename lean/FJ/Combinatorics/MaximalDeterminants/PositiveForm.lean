import FJ.Combinatorics.MaximalDeterminants.CubicNorm

/-! Positive definiteness in terms of quadratic forms. This lets us take
convex combinations without changing the order of elimination. -/

namespace FJ.MaxDet

variable {α β : Type} {I : List α} {A B : Matrix α α} {i : α}

theorem form_list (I : List α) (A : Matrix α α) (x : α → Rat) :
    form I A x = total I fun j => total I fun k => A j k*x k*x j := by
  simp only [form,mv,dot,total_mul]

theorem form_congr {x y : α → Rat} (h : ∀ i ∈ I, x i = y i) :
    form I A x = form I A y := by
  rw [form_list,form_list]
  exact total_congr fun j hj => total_congr fun k hk => by rw [h j hj,h k hk]

theorem form_line (I : List α) (A B : Matrix α α) (c d : Rat) (x : α → Rat) :
    form I (fun i j => c*A i j + d*B i j) x = c*form I A x + d*form I B x := by
  simp only [form_list,← mul_total,← total_add]
  exact total_congr fun _ _ => total_congr fun _ _ => by grind

theorem form_cons (s : Symmetric A) (i : α) (I : List α) (x : α → Rat) :
    form (i::I) A x = form I A x + 2*x i*dot I (A i) x + A i i*x i*x i := by
  simp only [form_list,total_cons,total_add]
  have e : total I (fun j => A j i*x i*x j) = total I (fun k => A i k*x k*x i) :=
    total_congr fun j _ => by rw [s j i]; grind
  rw [e,total_mul,dot]; grind

theorem form_schur (s : Symmetric A) (i : α) (I : List α) (x : α → Rat) :
    form I (schur A i i) x = form I A x - dot I (A i) x*dot I (A i) x/A i i := by
  simp only [form_list,dot,Rat.div_def,← total_mul,← mul_total,← total_sub]
  exact total_congr fun j _ => total_congr fun k _ => by unfold schur; rw [s j i]; grind

theorem form_complete (s : Symmetric A) (p : 0 < A i i) (I : List α) (x : α → Rat) :
    form (i::I) A x =
      form I (schur A i i) x + A i i*(x i + dot I (A i) x/A i i)*(x i + dot I (A i) x/A i i) := by
  rw [form_cons s,form_schur s]; grind

def PositiveOn (I : List α) (A : Matrix α α) :=
  ∀ x : α → Rat, (∃ i ∈ I, x i ≠ 0) → 0 < form I A x

theorem PD.forms (d : PD A I) (s : Symmetric A) : PositiveOn I A := by
  induction I generalizing A with
  | nil => simp [PositiveOn]
  | cons i I ih =>
    rw [pd_cons] at d
    intro x h
    rw [form_complete s d.1]
    by_cases v : ∃ j ∈ I, x j ≠ 0
    · have := ih d.2 (s.schur _) x v
      have := Rat.mul_nonneg (Rat.le_of_lt d.1) (sq_nonneg (x i + dot I (A i) x/A i i))
      grind
    have e : ∀ j ∈ I, x j = 0 := by grind
    have t : x i ≠ 0 := by grind
    have f : form I (schur A i i) x = 0 := by
      rw [form_congr (y := fun _ => 0) e]; simp [form_list]
    have z : dot I (A i) x = 0 := by
      rw [dot,total_congr (g := fun _ => 0) (fun j hj => by rw [e j hj,Rat.mul_zero])]; simp
    rw [f,z]; have := Rat.mul_pos d.1 (sq_pos t); grind

variable [DecidableEq α]

def minimizeAt (A : Matrix α α) (I : List α) (i : α) (x : α → Rat) :=
  fun j => if i = j then -dot I (A i) x/A i i else x j

theorem minimize_rest (hi : i ∉ I) (A : Matrix α α) (x : α → Rat) :
    ∀ j ∈ I, minimizeAt A I i x j = x j := fun _ _ => if_neg (by grind)

theorem minimized (hi : i ∉ I) (s : Symmetric A) (p : 0 < A i i) (x : α → Rat) :
    form (i::I) A (minimizeAt A I i x) = form I (schur A i i) x := by
  rw [form_complete s p,form_congr (minimize_rest hi A x),
    dot_congr (fun _ _ => rfl) (minimize_rest hi A x)]
  simp only [minimizeAt,↓reduceIte]; grind

theorem PositiveOn.pd (h : PositiveOn I A) (s : Symmetric A) (d : I.Nodup) : PD A I := by
  induction I generalizing A with
  | nil => trivial
  | cons i I ih =>
    obtain ⟨hi,v⟩ := List.nodup_cons.mp d
    have p : 0 < A i i := by
      have t := h (δ i) ⟨i,by simp,by simp⟩
      have a : ∀ j ∈ I, δ i j = 0 := fun _ _ => δ_zero (by grind)
      rw [form_cons s,form_congr (y := fun _ => 0) a,
        dot_congr (fun _ _ => rfl) a,δ_self] at t
      simpa [form_list,dot,Rat.zero_add] using t
    refine ⟨p,ih ?_ (s.schur i) v⟩
    rintro x ⟨j,hj,e⟩
    rw [← minimized hi s p]
    exact h _ ⟨j,by simp [hj],by rw [minimize_rest hi A x j hj]; exact e⟩

end FJ.MaxDet
