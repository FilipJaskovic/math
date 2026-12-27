import FJ.Combinatorics.MaximalDeterminants.Signs

/-!
Sharp rational Gram upper bounds. The index n below denotes the quotient
of the matrix order by four. In class three the argument applies also to
the relaxed positive definite Gram problem.
-/

namespace FJ.MaxDet

variable {α β : Type}

def ModFour (x a : Rat) := ∃ z : Int, x = a + 4*(z : Rat)
def base (n : Nat) : Rat := 4 * (n : Rat)
def ratio (n : Nat) (j : Rat) : Rat := (base n+j) / base n
def classes (n : Nat) : Nat := if n ≤ 2 then 5 else if n ≤ 15 then 6 else 7
def correction (n j : Nat) : Rat :=
  if j = 0 then 1 else if j = 1 then 1 + ratio n 1 else
  if j = 2 then (1 + ratio n 2)^2 else level (ratio n 3) (classes n)

theorem base_pos {n : Nat} (h : 0 < n) : 0 < base n :=
  Rat.mul_pos (by decide) (Rat.natCast_pos.mpr h)

theorem size_cast {m n j : Nat} (h : m = 4*n+j) : (m : Rat) = base n + (j : Rat) := by
  rw [h,Rat.natCast_add,Rat.natCast_mul]
  simp [base]

theorem gram_mod_four {A : Matrix α β} {I : List α} {J : List β} (p : Signs A I J)
    {n r : Nat} (size : J.length = 4*n+r) {i j : α} (hi : i ∈ I) (hj : j ∈ I)
    (e : rowSign J A i = rowSign J A j) : ModFour (gram J A i j) r := by
  obtain ⟨z,g⟩ := p.parity hi hj e
  refine ⟨(n : Int)+z,?_⟩
  rw [g,size_cast size,Rat.intCast_add,Rat.intCast_natCast]
  unfold base; grind

theorem mod_one_two {a x : Rat} (h : ModFour x a) (ha : a ≤ 2) :
    ∃ e : Rat, e*e = 1 ∧ a ≤ e*x := by
  obtain ⟨z,rfl⟩ := h
  by_cases hz : 0 ≤ z
  · have := Rat.intCast_nonneg.mpr hz
    exact ⟨1,by grind,by grind⟩
  have t : (z : Rat) ≤ -1 := by
    simpa using Rat.intCast_le_intCast.mpr (show z ≤ -1 by omega)
  exact ⟨-1,by grind,by grind⟩

theorem mod_three {x : Rat} (h : ModFour x 3) :
    (x = -1 ∨ ∃ e : Rat, e*e = 1 ∧ 3 ≤ e*x) ∧ x ≠ -3 := by
  obtain ⟨z,rfl⟩ := h
  by_cases hz : 0 ≤ z
  · have := Rat.intCast_nonneg.mpr hz
    exact ⟨.inr ⟨1,by grind,by grind⟩,by grind⟩
  by_cases ht : z = -1
  · subst z; simp only [Rat.intCast_neg,Rat.intCast_one]; grind
  have t : (z : Rat) ≤ -2 := by
    simpa using Rat.intCast_le_intCast.mpr (show z ≤ -2 by omega)
  exact ⟨.inr ⟨-1,by grind,by grind⟩,by grind⟩

theorem three_peak {n : Nat} (p : 0 < n) :
    1 ≤ ratio n 3 ∧ StrictEnvelope (ratio n 3) (classes n) := by
  have b := base_pos p
  have a : 1 ≤ (n : Rat) := by simpa using Rat.natCast_le_natCast.mpr p
  have e : ratio n 3 * base n = base n + 3 := Rat.div_mul_cancel (Rat.ne_of_gt b)
  have f : 1 ≤ ratio n 3 := Rat.le_of_mul_le_mul_right (by rw [e]; grind) b
  refine ⟨f,?_⟩
  unfold classes
  by_cases g : n ≤ 2
  · rw [if_pos g]
    have c : (n : Rat) ≤ 2 := by simpa using Rat.natCast_le_natCast.mpr g
    apply peak5
    · apply Rat.le_of_mul_le_mul_right _ b
      rw [e]; unfold base; grind
    · apply Rat.le_of_mul_le_mul_right _ b
      rw [e]; unfold base; grind
  rw [if_neg g]
  by_cases j : n ≤ 15
  · rw [if_pos j]
    have c : (n : Rat) ≤ 15 := by simpa using Rat.natCast_le_natCast.mpr j
    have d : 3 ≤ (n : Rat) := by simpa using Rat.natCast_le_natCast.mpr (show 3 ≤ n by omega)
    apply peak6
    · apply Rat.le_of_mul_le_mul_right _ b
      rw [e]; unfold base; grind
    · apply Rat.le_of_mul_le_mul_right _ b
      rw [e]; unfold base; grind
  rw [if_neg j]
  have c : 16 ≤ (n : Rat) := by simpa using Rat.natCast_le_natCast.mpr (show 16 ≤ n by omega)
  apply peak7 f
  apply Rat.le_of_mul_le_mul_right _ b
  rw [e]; unfold base; grind

variable [DecidableEq α] {I : List α} {G : Matrix α α} {n : Nat}

def remainder (n : Nat) (G : Matrix α α) : Matrix α α := fun i j => G i j - base n * δ i j

theorem remainder_symm (n : Nat) (s : Symmetric G) : Symmetric (remainder n G) := by
  intro i j
  rw [remainder,remainder,s i j,δ_symm]

theorem remainder_diag {a : Rat} (h : ∀ i ∈ I, G i i = base n + a) :
    ∀ i ∈ I, remainder n G i i = a := by
  intro i hi; rw [remainder,h i hi,δ_self]; grind

theorem remainder_off {i j : α} (ne : i ≠ j) : remainder n G i j = G i j := by
  rw [remainder,δ_zero ne]; grind

omit [DecidableEq α] in
theorem ratio_total {a : Rat} (h : (I.length : Rat) = base n + a) :
    total I (fun _ => (base n)⁻¹) = ratio n a := by
  rw [total_const,h,ratio,Rat.div_def]

theorem barba_gram (p : 0 < n) (d : I.Nodup) (len : I.length = 4*n+1)
    (s : Symmetric G) (pd : PD G I) (diagG : ∀ i ∈ I, G i i = base n + 1)
    (g : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ModFour (G i j) 1) :
    det G I ≤ base n ^ I.length * (1 + ratio n 1) := by
  have q := base_pos p
  have v := valid_residual q d pd
  have b : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Large (remainder n G) 1 i j := by
    intro i hi j hj ne
    unfold Large; rw [remainder_off ne]
    exact mod_one_two (g i hi j hj ne) (by decide)
  have h := one_class (remainder_symm n s) v (by decide) (remainder_diag diagG) b
  rw [ratio_total (a := 1) (by simpa using size_cast len),Rat.mul_one] at h
  rw [residual_det G (base n) q I]
  exact Rat.mul_le_mul_of_nonneg_left h (Rat.pow_nonneg (Rat.le_of_lt q))

theorem wojtas_gram (p : 0 < n) (d : I.Nodup) (len : I.length = 4*n+2)
    (s : Symmetric G) (pd : PD G I) (diagG : ∀ i ∈ I, G i i = base n + 2)
    (c : α → Bool) (g : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → c i = c j → ModFour (G i j) 2) :
    det G I ≤ base n ^ I.length * (1 + ratio n 2)^2 := by
  have q := base_pos p
  have v := valid_residual q d pd
  have b : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → c i = c j → Large (remainder n G) 2 i j := by
    intro i hi j hj ne e
    unfold Large; rw [remainder_off ne]
    exact mod_one_two (g i hi j hj ne e) Rat.le_refl
  have h := two_classes (remainder_symm n s) v (remainder_diag diagG) c b
  rw [ratio_total (a := 2) (by simpa using size_cast len)] at h
  rw [residual_det G (base n) q I]
  exact Rat.mul_le_mul_of_nonneg_left h (Rat.pow_nonneg (Rat.le_of_lt q))

theorem ehlich_kernel (diagG : ∀ i ∈ I, G i i = base n + 3)
    (g : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ModFour (G i j) 3) :
    Three (remainder n G) I ∧ (∀ i ∈ I, ∀ j ∈ I, remainder n G i j ≠ -3) := by
  refine ⟨⟨remainder_diag diagG,?_⟩,?_⟩
  · intro i hi j hj ne
    unfold Large; rw [remainder_off ne]
    exact (mod_three (g i hi j hj ne)).1
  · intro i hi j hj
    by_cases ne : i = j
    · subst j; rw [remainder_diag diagG i hi]; decide
    rw [remainder_off ne]
    exact (mod_three (g i hi j hj ne)).2

theorem ehlich_gram (p : 0 < n) (d : I.Nodup) (len : I.length = 4*n+3)
    (s : Symmetric G) (pd : PD G I) (diagG : ∀ i ∈ I, G i i = base n + 3)
    (g : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ModFour (G i j) 3) :
    det G I ≤ base n ^ I.length * level (ratio n 3) (classes n) := by
  have q := base_pos p
  have v := valid_residual q d pd
  obtain ⟨a,b⟩ := three_peak p
  have t := ratio_total (a := 3) (n := n) (I := I) (by simpa using size_cast len)
  have h := three_bound a b.weak (remainder_symm n s) v (ehlich_kernel diagG g).1
    (Rat.le_iff_lt_or_eq.mpr (Or.inr t))
  rw [residual_det G (base n) q I]
  exact Rat.mul_le_mul_of_nonneg_left h (Rat.pow_nonneg (Rat.le_of_lt q))

end FJ.MaxDet
