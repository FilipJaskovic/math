import FJ.Combinatorics.MaximalDeterminants.RankOne

/-!
Positive definiteness by symmetric elimination. Positivity is preserved by
permutations, and a nonsingular Gram matrix has positive pivots in every order.
-/

namespace FJ.MaxDet

variable {α β : Type}

def Symmetric (A : Matrix α α) := ∀ i j, A i j = A j i

def PD (A : Matrix α α) : List α → Prop
  | [] => True
  | i::I => 0 < A i i ∧ PD (schur A i i) I

@[simp] theorem pd_nil (A : Matrix α α) : PD A [] := trivial
theorem pd_cons (A : Matrix α α) (i : α) (I : List α) :
    PD A (i::I) ↔ 0 < A i i ∧ PD (schur A i i) I := Iff.rfl

theorem Symmetric.schur {A : Matrix α α} (s : Symmetric A) (i : α) :
    Symmetric (schur A i i) := by
  intro j k
  unfold FJ.MaxDet.schur
  rw [s j k,s j i,s k i,Rat.div_def,Rat.div_def]
  grind

theorem PD.congr {A B : Matrix α α} {I : List α} (h : PD A I)
    (e : ∀ i ∈ I, ∀ j ∈ I, A i j = B i j) : PD B I := by
  induction I generalizing A B with
  | nil => trivial
  | cons i I ih =>
    obtain ⟨p,h'⟩ := (pd_cons _ _ _).mp h
    rw [pd_cons]
    refine ⟨by rw [← e i (by simp) i (by simp)]; exact p, ih h' ?_⟩
    intro k hk l hl
    unfold schur
    simp only [e k (by simp [hk]) l (by simp [hl]), e i (by simp) i (by simp),
      e k (by simp [hk]) i (by simp),e i (by simp) l (by simp [hl])]

theorem PD.det_pos {A : Matrix α α} {I : List α} (h : PD A I) : 0 < det A I := by
  induction I generalizing A with
  | nil => rw [det_nil]; decide
  | cons i I ih =>
    obtain ⟨p,h'⟩ := (pd_cons _ _ _).mp h
    unfold det
    rw [pivot _ _ _ _ _ (Rat.ne_of_gt p)]
    exact Rat.mul_pos p (ih h')

theorem schur_decrease (A : Matrix α α) (s : Symmetric A) (i : α) (p : 0 < A i i)
    (j : α) : schur A i i j j ≤ A j j := by
  unfold schur
  rw [s j i, Rat.div_def]
  have z := Rat.mul_nonneg (sq_nonneg (A i j)) (Rat.le_of_lt (Rat.inv_pos.mpr p))
  rw [show A i j * (A i i)⁻¹ * A i j = A i j * A i j * (A i i)⁻¹ by grind]
  grind

theorem PD.diagonal {A : Matrix α α} {I : List α} (h : PD A I) (s : Symmetric A)
    {i : α} (hi : i ∈ I) : 0 < A i i := by
  induction I generalizing A with
  | nil => simp at hi
  | cons j l ih =>
    obtain ⟨p,h'⟩ := (pd_cons _ _ _).mp h
    rcases List.mem_cons.mp hi with rfl|e
    · exact p
    have := ih h' (s.schur j) e
    have := schur_decrease A s j p i
    grind

theorem PD.swap {A : Matrix α α} {i j : α} {I : List α} (h : PD A (i::j::I))
    (s : Symmetric A) : PD A (j::i::I) := by
  have b := h.diagonal s (i := j) (by simp)
  obtain ⟨a,t⟩ := (pd_cons _ _ _).mp h
  obtain ⟨c,u⟩ := (pd_cons _ _ _).mp t
  have eq : schur A i i j j * A i i = schur A j j i i * A j j := by
    unfold schur
    have ai := Rat.ne_of_gt a
    have bj := Rat.ne_of_gt b
    grind
  have d : 0 < schur A j j i i := by
    have z := Rat.mul_pos c a
    rw [eq] at z
    apply Rat.lt_of_mul_lt_mul_right (c := A j j) _ (Rat.le_of_lt b)
    simpa using z
  rw [pd_cons,pd_cons]
  refine ⟨b,d,?_⟩
  have e : schur (schur A i i) j j = schur (schur A j j) i i := by
    funext k l
    have ai := Rat.ne_of_gt a
    have bj := Rat.ne_of_gt b
    have cz := Rat.ne_of_gt c
    have dz := Rat.ne_of_gt d
    unfold schur at cz dz ⊢
    rw [s j i] at cz dz ⊢
    grind
  rwa [← e]

theorem PD.perm {A : Matrix α α} {I J : List α} (h : PD A I)
    (s : Symmetric A) (p : I.Perm J) : PD A J := by
  induction p generalizing A with
  | nil => trivial
  | cons i _ ih =>
    rw [pd_cons] at *
    exact ⟨h.1, ih h.2 (s.schur i)⟩
  | swap => exact h.swap s
  | trans _ _ ih ig => exact ig (ih h s) s

theorem PD.append_left {A : Matrix α α} {P I : List α} (h : PD A (P ++ I)) :
    PD A P := by
  induction P generalizing A with
  | nil => trivial
  | cons i P ih =>
    rw [List.cons_append,pd_cons] at h
    exact (pd_cons _ _ _).mpr ⟨h.1,ih h.2⟩

theorem PD.drop_first {A : Matrix α α} {I : List α} {i : α}
    (h : PD A (i::I)) (s : Symmetric A) : PD A I := by
  have p : (i::I).Perm (I ++ [i]) := List.perm_append_comm (l₁ := [i]) (l₂ := I)
  exact (h.perm s p).append_left

def project (J : List β) (A : Matrix α β) (i : α) : Matrix α β :=
  fun k j => A k j + -(gram J A k i / gram J A i i) * A i j

theorem projected_gram (J : List β) (A : Matrix α β) (i : α) (h : gram J A i i ≠ 0) :
    schur (gram J A) i i = gram J (project J A i) := by
  funext k l
  let c := fun x => -(gram J A x i / gram J A i i)
  have ex (x : α) : project J A i x = fun j => 1 * A x j + c x * A i j := by
    funext j; simp [project,c]
  rw [gram_at J (project J A i),ex k,dot_linear,dot_comm J (A k),
    dot_comm J (A i),ex l,dot_linear,dot_linear]
  simp only [← gram_at J A, c,schur]
  rw [gram_symm J A l k, gram_symm J A i k, gram_symm J A i l]
  grind

theorem gram_PD {J : List β} {A : Matrix α β} {I : List α} (h : det (gram J A) I ≠ 0) :
    PD (gram J A) I := by
  induction I generalizing A with
  | nil => trivial
  | cons i I ih =>
    have p : gram J A i i ≠ 0 := by
      intro hp
      have z := dot_zero (J := J) (f := A i) hp
      apply h
      unfold det
      rw [expand]
      apply lap_zero
      intro k _
      exact (total_congr (l := J) (f := fun j => A i j * A k j)
        (g := fun _ => 0) (fun j hj => by simp [z j hj])).trans (by simp)
    rw [pd_cons,projected_gram J A i p]
    refine ⟨Rat.lt_of_le_of_ne (dot_nonneg J (A i)) (Ne.symm p),ih ?_⟩
    unfold det at h
    rw [pivot _ _ _ _ _ p,projected_gram J A i p] at h
    intro hz
    exact h (Rat.mul_eq_zero.mpr (.inr hz))

theorem prod_bound {a b : α → Rat} {I : List α} (p : ∀ i ∈ I, 0 < a i)
    (h : ∀ i ∈ I, a i ≤ b i) : prod I a ≤ prod I b := by
  induction I with
  | nil => exact Rat.le_refl
  | cons i I ih =>
    have t : ∀ j ∈ I, 0 < a j := fun j hj => p j (by simp [hj])
    have e := h i (by simp)
    have z := Rat.le_trans (Rat.le_of_lt (p i (by simp))) e
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right e (Rat.le_of_lt (prod_pos t)))
      (Rat.mul_le_mul_of_nonneg_left (ih t (fun j hj => h j (by simp [hj]))) z)

theorem PD.hadamard {A : Matrix α α} {I : List α} (h : PD A I) (s : Symmetric A) :
    det A I ≤ prod I (fun i => A i i) := by
  induction I generalizing A with
  | nil => exact Rat.le_refl
  | cons i I ih =>
    obtain ⟨p,t⟩ := (pd_cons _ _ _).mp h
    unfold det
    rw [pivot _ _ _ _ _ (Rat.ne_of_gt p),prod_cons]
    apply Rat.mul_le_mul_of_nonneg_left _ (Rat.le_of_lt p)
    exact Rat.le_trans (ih t (s.schur i)) (prod_bound (fun _ hj => t.diagonal (s.schur i) hj)
      (fun j _ => schur_decrease A s i p j))

theorem hadamard {J : List β} (d : J.Nodup) (A : Matrix α β) (I : List α)
    (len : I.length = J.length) :
    minor A I J * minor A I J ≤ prod I (fun i => dot J (A i) (A i)) := by
  rw [← gram_det d A I len]
  by_cases h : det (gram J A) I = 0
  · rw [h]
    clear h len
    induction I with
    | nil => rw [prod_nil]; decide
    | cons i I ih => exact Rat.mul_nonneg (dot_nonneg _ _) ih
  exact (gram_PD h).hadamard (gram_symm J A)

end FJ.MaxDet
