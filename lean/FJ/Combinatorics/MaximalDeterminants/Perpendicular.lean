import FJ.Combinatorics.MaximalDeterminants.ProjectionLattice

/-! A common denominator for all sign vectors in the orthogonal complement.
In particular, the first nonzero inner product cannot be arbitrarily small. -/

namespace FJ.MaxDet

variable {α β : Type} [DecidableEq α] [DecidableEq β] {I : List α} {J K : List β}
  {U : Matrix α β} {x y : β → Rat} {n : Rat} {h : Nat}

def Perpendicular (I : List α) (J : List β) (U : Matrix α β) (x : β → Rat) :=
  (∀ j ∈ J, Sign (x j)) ∧ ∀ i ∈ I, dot J (U i) x = 0

omit [DecidableEq α] [DecidableEq β] in
theorem Perpendicular.size (v : Perpendicular I J U x) : dot J x x = J.length := by
  rw [dot,total_congr (g := fun _ => 1) (fun j hj => (v.1 j hj).square),total_const,Rat.mul_one]

omit [DecidableEq α] in
theorem divide_border (s : Signs U I J) (e : Integral (n/4))
    (p : 0 < K.length) (d : K.Nodup) (b : K ⊆ J)
    (u : ∀ i ∈ J, Sign (x i)) (v : ∀ i ∈ J, Sign (y i)) :
    Integral (det (fringe (remainderGram I U n) x y 0) (lastIndex K)/(4:Rat)^(K.length-1)) := by
  cases K with
  | nil => simp at p
  | cons k K =>
    have w : lastIndex (k::K) ⊆ lastIndex J := by
      rintro (_|i) hi
      · simp [lastIndex]
      exact last_some.mpr (b (last_some.mp hi))
    rw [List.length_cons,Nat.add_sub_cancel,← fringe_divided d,det]
    exact integral_minor fun i hi j hj =>
      fringe_integral s e (b (by simp)) u v i (w hi) j (w hj)

theorem Hadamard.common_denominator (g : Hadamard I J U) (d : I.Nodup) (e : J.Nodup)
    (p : 0 < h) (l : I.length+h = J.length) (q : J.length%4 = 0) :
    ∃ a : Rat, 0 < a ∧ a*4^(h-1) ≤ (h : Rat)^h ∧
      ∀ x y, Perpendicular I J U x → Perpendicular I J U y →
        Integral (a*(dot J x y/J.length)) := by
  let n : Rat := J.length
  have v : 0 < n := Rat.natCast_pos.mpr (by omega)
  have f : n-I.length = (h : Rat) := by unfold n; rw [← l,Rat.natCast_add]; grind
  have w : Integral (n/4) := by
    refine ⟨(J.length/4 : Nat),?_⟩
    rw [Rat.intCast_natCast]
    have t : n = 4*((J.length/4 : Nat) : Rat) := by
      unfold n; rw [show (4 : Rat) = ((4 : Nat) : Rat) from rfl,← Rat.natCast_mul]
      exact Rat.natCast_inj.mpr (by omega)
    rw [t]; grind
  have r := g.2.remainder g.1 d e v rfl f
  obtain ⟨K,b,len,u,z,c,j⟩ := r.minor_bound (fun _ hi => g.1.remainder_diag f hi)
  have t := Rat.pow_pos (n := h-1) (show (0 : Rat) < 4 by decide)
  refine ⟨det (remainderGram I U n) K / 4^(h-1),div_pos z t,?_,?_⟩
  · rw [Rat.div_mul_cancel (Rat.ne_of_gt t)]; exact c
  intro x y a m
  have k := divide_border g.1 w (K := K) (by omega) u b a.1 m.1
  rw [len,j x y (fixed_remainder e a.2) (fixed_remainder e m.2)] at k
  refine Eq.mpr (congrArg Integral ?_) (Integral.zero.sub k)
  unfold n; grind

theorem Hadamard.small_perp (g : Hadamard I J U) (d : I.Nodup) (e : J.Nodup)
    (p : 0 < h) (l : I.length+h = J.length) (q : J.length%4 = 0)
    (u : Perpendicular I J U x) (v : Perpendicular I J U y)
    (z : dot J x y ≠ 0) {b : Rat} (w : AbsLe (dot J x y) b) :
    (J.length : Rat)*4^(h-1) ≤ b*(h:Rat)^h := by
  obtain ⟨a,r,c,m⟩ := g.common_denominator d e p l q
  have n : 0 < (J.length : Rat) := Rat.natCast_pos.mpr (by omega)
  have t : a*(dot J x y/J.length) ≠ 0 := by
    intro t; have := (Rat.mul_eq_zero.mp t).resolve_left (Rat.ne_of_gt r); grind
  have k := m x y u v
  obtain ⟨b₀,s⟩ := k
  have y₁ : b₀ ≠ 0 := by intro f; subst b₀; simp at s; exact t s
  have h₁ := (AbsLe.self (Rat.le_of_lt r)).mul (w.div n)
  rw [s] at h₁
  have y₂ : 1 ≤ a*(b/J.length) := by
    rcases (show 1 ≤ b₀ ∨ b₀ ≤ -1 by omega) with f|f
    · have h₂ := Rat.intCast_le_intCast.mpr f
      rw [Rat.intCast_one] at h₂
      exact Rat.le_trans h₂ h₁.2
    have h₂ := Rat.intCast_le_intCast.mpr f
    rw [Rat.intCast_neg,Rat.intCast_one] at h₂
    unfold AbsLe at h₁; grind
  have z₁ : (J.length : Rat) ≤ a*b := by
    have := Rat.mul_le_mul_of_nonneg_right y₂ (Rat.le_of_lt n)
    rwa [Rat.one_mul,Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt n)] at this
  have u₁ := Rat.mul_le_mul_of_nonneg_right z₁
    (Rat.pow_nonneg (n := h-1) (show (0 : Rat) ≤ 4 by decide))
  have u₂ := Rat.mul_le_mul_of_nonneg_left c w.nonneg
  grind

end FJ.MaxDet
