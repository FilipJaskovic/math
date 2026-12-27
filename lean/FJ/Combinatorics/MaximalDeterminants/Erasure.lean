import FJ.Combinatorics.MaximalDeterminants.Frobenius

/-! A diagonal-free lower bound for integer perturbations of sign rectangles.
The row caps are implemented as rational weights in the column Gram matrix. -/

namespace FJ.MaxDet

variable {α β : Type}

theorem int_square (x : Rat) (h : Integral x) : x ≤ x*x ∧ -x ≤ x*x := by
  obtain ⟨z,rfl⟩ := h
  have a : z ≤ z*z ∧ -z ≤ z*z := by
    rcases Int.le_total z 0 with b|b
    · have h : 0 ≤ (-z)*(-z-1) := by
        by_cases e : z = 0
        · rw [e]; decide
        exact Int.mul_nonneg (by omega) (by omega)
      have := Int.mul_nonneg_of_nonpos_of_nonpos b b
      rw [show (-z)*(-z-1) = z*z+z by grind] at h
      omega
    · have h : 0 ≤ z*(z-1) := by
        by_cases e : z = 0
        · rw [e]; decide
        exact Int.mul_nonneg b (by omega)
      have := Int.mul_nonneg b b
      rw [show z*(z-1) = z*z-z by grind] at h
      omega
  rw [← Rat.intCast_mul,← Rat.intCast_neg]
  exact ⟨Rat.intCast_le_intCast.mpr a.1,Rat.intCast_le_intCast.mpr a.2⟩

theorem integer_entry {x t : Rat} (h : Integral x) (g : Sign t) :
    1 - (x-t)*(x-t) ≤ x*x ∧ x*x ≤ 1 + 3*((x-t)*(x-t)) := by
  have z := int_square (x-t) (h.sub g.integral)
  have e : x*x = t*t+2*t*(x-t)+(x-t)*(x-t) := by grind
  rcases g with rfl|rfl <;> grind

theorem integer_row {J : List β} {x t : β → Rat}
    (h : ∀ j ∈ J, Integral (x j)) (g : ∀ j ∈ J, Sign (t j)) :
    let E := dot J (fun j => x j-t j) (fun j => x j-t j)
    (J.length : Rat) - E ≤ dot J x x ∧ dot J x x ≤ J.length + 3*E := by
  have lo := total_mono (l := J) (fun j hj => (integer_entry (h j hj) (g j hj)).1)
  have hi := total_mono (l := J) (fun j hj => (integer_entry (h j hj) (g j hj)).2)
  rw [total_sub,total_const,Rat.mul_one] at lo
  rw [total_add,total_const,Rat.mul_one,mul_total] at hi
  exact ⟨lo,hi⟩

def shrink (s x : Rat) := if x ≤ s then 1 else s/x

theorem shrink_bounds {s x : Rat} (p : 0 ≤ s) :
    0 ≤ shrink s x ∧ shrink s x ≤ 1 ∧ shrink s x*x ≤ s ∧
    ∀ a : Rat, a ≤ x → a ≤ s → a ≤ shrink s x*x := by
  unfold shrink
  split
  · rw [Rat.one_mul]; grind
  · have b : 0 < x := by grind
    rw [Rat.div_mul_cancel (Rat.ne_of_gt b)]
    have z := Rat.mul_nonneg p (Rat.le_of_lt (Rat.inv_pos.mpr b))
    rw [← Rat.div_def] at z
    rw [div_le b]; grind

variable [DecidableEq α] {I : List α} {J : List β} {A X T : Matrix α β}

theorem capped_energy {w : α → Rat} {b : Rat} (p : ∀ i ∈ I, 0 ≤ w i)
    (h : ∀ i ∈ I, w i ≤ 1) (c : ∀ i ∈ I, w i * gram J A i i ≤ b)
    (D : α → Rat) (d : I.Nodup) :
    let m := total I (fun i => w i * gram J A i i)
    m * (m - J.length * b) ≤ J.length * gramError I J A D := by
  intro m
  let G := gram J A
  let E := subM G (diag D)
  have u (i : α) (hi : i ∈ I) : total I (fun j => w i*w j*(G i j*G i j)) ≤
      total I (fun j => E i j * E i j) + b * (w i*G i i) := by
    have e : ∀ j ∈ I, w i*w j*(G i j*G i j) ≤
        E i j * E i j + δ i j * (b*(w i*G i i)) := by
      intro j hj
      by_cases ne : i = j
      · subst j
        have q := Rat.mul_nonneg (p i hi) (dot_nonneg J (A i))
        have g := Rat.mul_le_mul_of_nonneg_right (c i hi) q
        change w i * G i i * (w i * G i i) ≤ b * (w i * G i i) at g
        rw [δ_self,Rat.one_mul,show w i*w i*(G i i*G i i) = w i*G i i*(w i*G i i) by grind]
        have := sq_nonneg (E i i)
        grind
      rw [δ_zero ne,Rat.zero_mul,Rat.add_zero,show E i j = G i j by
        unfold E subM diag; rw [δ_zero ne]; grind]
      have ht := mul_mono (p i hi) (p j hj) (h i hi) (h j hj)
      rw [Rat.one_mul] at ht
      have z := Rat.mul_le_mul_of_nonneg_right ht (sq_nonneg (G i j))
      simpa using z
    have t := total_mono e
    rwa [total_add,total_δ d hi (fun _ => b*(w i*G i i))] at t
  have t := total_mono u
  rw [total_add,mul_total] at t
  change total I (fun i => total I (fun j => w i*w j*(gram J A i j*gram J A i j))) ≤
    gramError I J A D + b*m at t
  rw [← weighted_energy] at t
  have z := trace_bound J (weightedColumn I w A)
  rw [weighted_trace] at z
  have le : m*m ≤ J.length*(gramError I J A D + b*m) :=
    Rat.le_trans z (Rat.mul_le_mul_of_nonneg_left t Rat.natCast_nonneg)
  rw [show m*(m-J.length*b) = m*m-J.length*(b*m) by grind]
  rw [Rat.mul_add] at le
  grind

/-- Here B is the integer part of the budget and u is the number of entries
left after as many erasures as possible. D is an arbitrary diagonal. -/
theorem erasure_lower (d : I.Nodup) (h : Signs T I J)
    (z : ∀ i ∈ I, ∀ j ∈ J, Integral (X i j)) {B : Nat}
    (cost : energy I J (subM X T) ≤ B) (D : α → Rat) :
    let u : Rat := ((I.length * J.length - B : Nat) : Rat)
    u * (u - J.length* (J.length : Rat)) ≤ J.length * gramError I J X D := by
  intro u
  let s : Rat := J.length
  let G := gram J X
  let w := fun i => shrink s (G i i)
  let m := total I (fun i => w i * G i i)
  have a (i : α) := shrink_bounds (s := s) (x := G i i) Rat.natCast_nonneg
  have g : m * (m-s*s) ≤ s * gramError I J X D :=
    capped_energy (w := w) (b := s) (fun i _ => (a i).1) (fun i _ => (a i).2.1)
      (fun i _ => (a i).2.2.1) D d
  have e : u ≤ m := by
    by_cases b : B ≤ I.length * J.length
    · have low : (I.length : Rat)*s - energy I J (subM X T) ≤ m := by
        rw [← total_const,energy,tr,← total_sub]
        apply total_mono
        intro i hi
        have t := (integer_row (z i hi) (h i hi)).1
        apply (a i).2.2.2 _ t
        have := dot_nonneg J (subM X T i)
        change s - dot J (subM X T i) (subM X T i) ≤ s
        grind
      have ue : u + (B : Rat) = (I.length : Rat)*s := by
        unfold u s
        rw [← Rat.natCast_add,Nat.sub_add_cancel b,Rat.natCast_mul]
      grind
    · have eq : u = 0 := by unfold u; rw [Nat.sub_eq_zero_of_le (by omega)]; simp
      rw [eq]
      exact total_nonneg fun i _ => Rat.mul_nonneg (a i).1 (dot_nonneg _ _)
  have nn : 0 ≤ u := Rat.natCast_nonneg
  have b : 0 ≤ s := Rat.natCast_nonneg
  change u*(u-s*s) ≤ s * gramError I J X D
  by_cases small : u ≤ s*s
  · have bt := Rat.mul_le_mul_of_nonneg_left small nn
    have nonneg := Rat.mul_nonneg b (energy_nonneg I I (subM (gram J X) (diag D)))
    change 0 ≤ s * gramError I J X D at nonneg
    rw [show u*(u-s*s) = u*u-u*(s*s) by grind]; grind
  exact Rat.le_trans (mul_mono nn (by grind) e (by grind)) g

end FJ.MaxDet
