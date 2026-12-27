import FJ.Combinatorics.MaximalDeterminants.Averaging

/-! Exact comparisons of the seven possible equal-weight determinants. -/

namespace FJ.MaxDet

theorem mul_mono {a b c d : Rat} (ha : 0 ≤ a) (hc : 0 ≤ c) (h : a ≤ b) (g : c ≤ d) :
    a * c ≤ b * d :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h hc)
    (Rat.mul_le_mul_of_nonneg_left g (Rat.le_trans ha h))

private def tail (c d e x : Rat) := x*x*(c + x*(d+x*e))
private def test (a b c d e x : Rat) := a + x*(b-tail c d e x)

private theorem tail_mono {c d e x y : Rat} (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (px : 0 ≤ x) (h : x ≤ y) : tail c d e x ≤ tail c d e y := by
  have a := Rat.add_nonneg hd (Rat.mul_nonneg px he)
  have b := Rat.add_nonneg hc (Rat.mul_nonneg px a)
  exact mul_mono (sq_nonneg x) b (mul_mono px px h h)
    (Rat.add_le_add_left.mpr (mul_mono px a h
      (Rat.add_le_add_left.mpr (Rat.mul_le_mul_of_nonneg_right h he))))

private theorem before {a b c d e x z : Rat} (ha : 0 < a)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hx : 0 < x) (h : x ≤ z) (v : 0 < test a b c d e z) : 0 < test a b c d e x := by
  have nv := Rat.le_of_lt hx
  have t := tail_mono hc hd he nv h
  have m := Rat.mul_le_mul_of_nonneg_left t nv
  have g : 0 < a + x*(b-tail c d e z) := by
    by_cases q : 0 ≤ b-tail c d e z
    · have := Rat.mul_nonneg nv q; grind
    · have u := Rat.mul_le_mul_of_nonneg_right h (show 0 ≤ -(b-tail c d e z) by grind)
      rw [Rat.mul_neg,Rat.mul_neg] at u
      unfold test at v; grind
  unfold test
  rw [show a+x*(b-tail c d e x) = a+x*(b-tail c d e z)+(x*tail c d e z-x*tail c d e x) by grind]
  grind

private theorem after {a b c d e x z : Rat} (ha : 0 < a)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hz : 0 < z) (h : z ≤ x) (v : test a b c d e z < 0) : test a b c d e x < 0 := by
  have nz := Rat.le_of_lt hz
  have t := tail_mono hc hd he nz h
  have m := Rat.mul_le_mul_of_nonneg_left t (Rat.le_trans nz h)
  unfold test at v ⊢
  have g : 0 ≤ -(b-tail c d e z) := by
    by_cases q : 0 ≤ b-tail c d e z
    · have := Rat.mul_nonneg nz q; grind
    · grind
  have u := Rat.mul_le_mul_of_nonneg_right h g
  rw [Rat.mul_neg,Rat.mul_neg] at u
  rw [show a+x*(b-tail c d e x) = a+x*(b-tail c d e z)+(x*tail c d e z-x*tail c d e x) by grind]
  grind

private theorem forward {x a b c d e z f g D : Rat} (hdn : 0 < D)
    (ha : 0 < a) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hx : 0 < x) (h : x ≤ z) (v : 0 < test a b c d e z)
    (eq : (g-f)*D = x*x*test a b c d e x) : f < g := by
  have u := Rat.mul_pos (Rat.mul_pos hx hx) (before ha hc hd he hx h v)
  rw [← eq] at u
  rw [Rat.lt_iff_sub_pos]
  exact Rat.lt_of_mul_lt_mul_right (by simpa using u) (Rat.le_of_lt hdn)

private theorem backward {x a b c d e z f g D : Rat} (hdn : 0 < D)
    (ha : 0 < a) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hz : 0 < z) (h : z ≤ x) (v : test a b c d e z < 0)
    (eq : (g-f)*D = x*x*test a b c d e x) : g < f := by
  have hx : 0 < x := by grind
  have u := Rat.mul_lt_mul_of_pos_left (after ha hc hd he hz h v) (Rat.mul_pos hx hx)
  rw [← eq,Rat.mul_zero] at u
  have neg := Rat.lt_of_mul_lt_mul_right (a := g-f) (b := 0) (by rwa [Rat.zero_mul]) (Rat.le_of_lt hdn)
  grind

private theorem diff1 (s : Rat) :
    (level s 2 - level s 1) * 1 = s*s*test 2 0 0 0 0 s := by
  simp only [level, test, tail, Nat.reduceSub, Rat.natCast_ofNat]
  grind

private theorem diff2 (s : Rat) :
    (level s 3 - level s 2) * 27 = s*s*test 18 16 0 0 0 s := by
  simp only [level, test, tail, Nat.reduceSub, Rat.natCast_ofNat]
  grind

private theorem diff3 (s : Rat) :
    (level s 4 - level s 3) * 27 = s*s*test 9 11 0 0 0 s := by
  simp only [level, test, tail, Nat.reduceSub, Rat.natCast_ofNat]
  grind

private theorem diff4 (s : Rat) :
    (level s 5 - level s 4) * 3125 = s*s*test 625 875 256 0 0 s := by
  simp only [level, test, tail, Nat.reduceSub, Rat.natCast_ofNat]
  grind

private theorem diff5 (s : Rat) :
    (level s 6 - level s 5) * 2278125 = s*s*test 303750 459000 263376 100000 0 s := by
  simp only [level, test, tail, Nat.reduceSub, Rat.natCast_ofNat]
  grind

private theorem diff6 (s : Rat) :
    (level s 7 - level s 6) * 600362847 = s*s*test 57177414 90757800 73445904 46803232 8957952 s := by
  simp only [level, test, tail, Nat.reduceSub, Rat.natCast_ofNat]
  grind

def StrictEnvelope (s : Rat) (k : Nat) :=
  1 < level s k ∧ ∀ m : Nat, 1 ≤ m → m ≤ 7 → m ≠ k → level s m < level s k

theorem StrictEnvelope.weak {s : Rat} {k : Nat} (h : StrictEnvelope s k) :
    Envelope s (level s k) := by
  refine ⟨Rat.le_of_lt h.1,fun i hi gi => ?_⟩
  by_cases e : i = k
  · rw [e]; exact Rat.le_refl
  · exact Rat.le_of_lt (h.2 i hi gi e)

private theorem rise {s : Rat} (a : 1 ≤ s) (b : s ≤ 7/4) :
    1 < level s 1 ∧ level s 1 < level s 2 ∧ level s 2 < level s 3 ∧
    level s 3 < level s 4 ∧ level s 4 < level s 5 := by
  have p : 0 < s := by grind
  have h1 := forward (by grind) (by grind) (by grind) (by grind) (by grind)
    p b (by unfold test tail; grind) (diff1 s)
  have h2 := forward (by grind) (by grind) (by grind) (by grind) (by grind)
    p b (by unfold test tail; grind) (diff2 s)
  have h3 := forward (by grind) (by grind) (by grind) (by grind) (by grind)
    p b (by unfold test tail; grind) (diff3 s)
  have h4 := forward (by grind) (by grind) (by grind) (by grind) (by grind)
    p b (by unfold test tail; grind) (diff4 s)
  exact ⟨by simp [level]; grind,h1,h2,h3,h4⟩

private theorem peak {s : Rat} {k : Nat} (a : 1 ≤ s) (b : s ≤ 7/4)
    (pk : (k = 5 ∧ level s 7 < level s 6 ∧ level s 6 < level s 5) ∨
          (k = 6 ∧ level s 5 < level s 6 ∧ level s 7 < level s 6) ∨
          (k = 7 ∧ level s 5 < level s 6 ∧ level s 6 < level s 7)) :
    StrictEnvelope s k := by
  obtain ⟨t,h1,h2,h3,h4⟩ := rise a b
  constructor
  · grind
  intro m u v ne
  have : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by omega
  grind

theorem peak5 {s : Rat} (lo : 11/8 ≤ s) (hi : s ≤ 7/4) : StrictEnvelope s 5 := by
  have h5 := backward (by grind) (by grind) (by grind) (by grind) (by grind)
    (by grind) lo (by unfold test tail; grind) (diff5 s)
  have h6 := backward (by grind) (by grind) (by grind) (by grind) (by grind)
    (by grind) (show 63/60 ≤ s by grind) (by unfold test tail; grind) (diff6 s)
  exact peak (by grind) hi (.inl ⟨rfl,h6,h5⟩)

theorem peak6 {s : Rat} (lo : 63/60 ≤ s) (hi : s ≤ 15/12) : StrictEnvelope s 6 := by
  have h5 := forward (by grind) (by grind) (by grind) (by grind) (by grind)
    (by grind) hi (by unfold test tail; grind) (diff5 s)
  have h6 := backward (by grind) (by grind) (by grind) (by grind) (by grind)
    (by grind) lo (by unfold test tail; grind) (diff6 s)
  exact peak (by grind) (by grind) (.inr (.inl ⟨rfl,h5,h6⟩))

theorem peak7 {s : Rat} (lo : 1 ≤ s) (hi : s ≤ 67/64) : StrictEnvelope s 7 := by
  have h5 := forward (by grind) (by grind) (by grind) (by grind) (by grind)
    (by grind) (show s ≤ 15/12 by grind) (by unfold test tail; grind) (diff5 s)
  have h6 := forward (by grind) (by grind) (by grind) (by grind) (by grind)
    (by grind) hi (by unfold test tail; grind) (diff6 s)
  exact peak lo (by grind) (.inr (.inr ⟨rfl,h5,h6⟩))

end FJ.MaxDet
