import FJ.Combinatorics.MaximalDeterminants.Weighted

/-!
For a pair of rows whose correlation has absolute value at least the
diagonal of C, an endpoint is as good as the original pair. Equality
forces the two columns to agree up to sign on the whole support.
-/

namespace FJ.MaxDet

variable {α : Type}

def contrast (C : Matrix α α) (e : Rat) (i j : α) := C i i + C j j - 2*e*C i j

theorem contrast_step {C : Matrix α α} (s : Symmetric C) {e : Rat} (he : e*e = 1)
    (w : α → Rat) (k i j : α) :
    contrast C e i j - contrast (step w C k) e i j =
      (C k i - e*C k j) * (C k i - e*C k j) * ((w k)⁻¹ + C k k)⁻¹ := by
  unfold contrast step
  rw [s i k,s j k]
  simp only [Rat.div_def]
  grind

variable [DecidableEq α]

theorem contrast_sweep {C : Matrix α α} (s : Symmetric C) {e : Rat} (he : e*e = 1)
    {w : α → Rat} {P : List α} (d : P.Nodup) (p : PD (shifted w C) P) (i j : α) :
    contrast (sweep w C P) e i j ≤ contrast C e i j ∧
    (contrast (sweep w C P) e i j = contrast C e i j →
      ∀ k ∈ P, C k i = e * C k j) := by
  induction P generalizing C with
  | nil => simp [sweep]
  | cons k P ih =>
    obtain ⟨hk,d⟩ := List.nodup_cons.mp d
    obtain ⟨a,t⟩ := (pd_step hk _ _).mp p
    have b := Rat.inv_pos.mpr a
    obtain ⟨u,v⟩ := ih (s.step w k) d t
    have eq := contrast_step s he w k i j
    have z := Rat.mul_nonneg (sq_nonneg (C k i - e*C k j)) (Rat.le_of_lt b)
    rw [← eq] at z
    rw [sweep]
    refine ⟨by grind,fun g => ?_⟩
    have same : contrast (step w C k) e i j = contrast C e i j := by grind
    have rel : C k i = e * C k j := by
      rw [same,Rat.sub_self] at eq
      have q := (Rat.mul_eq_zero.mp eq.symm).resolve_right (Rat.ne_of_gt b)
      have := Rat.mul_eq_zero.mp q
      grind
    intro l hl
    rcases List.mem_cons.mp hl with rfl|hl
    · exact rel
    have y := v (g.trans same.symm) l hl
    unfold step at y
    rw [rel] at y
    grind

def pairValue (x y u v t : Rat) :=
  (1 + x*u) * (1 + y*v) - x*y*(t*t)

private theorem negative_pair {x y u v t m : Rat} (hx : 0 < x) (hy : 0 < y)
    (h : u < 0) (p : 0 < 1 + y*v) (hm : 0 ≤ m) (hv : v ≤ m) :
    pairValue x y u v t < 1 + (x+y)*m := by
  have a : x*u < 0 := by
    have g := Rat.mul_lt_mul_of_pos_left h hx
    simpa using g
  have b := Rat.mul_lt_mul_of_pos_right (show 1+x*u < 1 by grind) p
  have c := Rat.mul_nonneg (Rat.le_of_lt (Rat.mul_pos hx hy)) (sq_nonneg t)
  have d := Rat.mul_nonneg (Rat.le_of_lt hx) hm
  have e := Rat.mul_le_mul_of_nonneg_left hv (Rat.le_of_lt hy)
  unfold pairValue
  rw [Rat.add_mul]
  simp only [Rat.one_mul] at b
  grind

theorem pair_transfer {x y u v t m e : Rat} (hx : 0 < x) (hy : 0 < y)
    (pu : 0 < 1 + x*u) (pv : 0 < 1 + y*v)
    (hm : 0 ≤ m) (hu : u ≤ m) (hv : v ≤ m)
    (he : e*e = 1) (hs : u + v ≤ 2*e*t) :
    pairValue x y u v t ≤ 1 + (x+y)*m ∧
    (pairValue x y u v t = 1 + (x+y)*m → u + v = 2*e*t) := by
  by_cases a : u < 0
  · have := negative_pair (t := t) hx hy a pv hm hv
    grind
  by_cases b : v < 0
  · have := negative_pair (t := t) hy hx b pu hm hu
    rw [show pairValue y x v u t = pairValue x y u v t by unfold pairValue; grind,
        Rat.add_comm y x] at this
    grind
  have nx := Rat.le_of_lt hx
  have ny := Rat.le_of_lt hy
  have d1 := Rat.mul_le_mul_of_nonneg_left hu nx
  have d2 := Rat.mul_le_mul_of_nonneg_left hv ny
  have s1 : 0 ≤ 2*e*t - (u+v) := by grind
  have s2 : 0 ≤ 2*e*t + (u+v) := by grind
  have z := Rat.mul_nonneg s1 s2
  have eq : 4*(t*t-u*v) =
      (2*e*t - (u+v))*(2*e*t + (u+v)) + (u-v)*(u-v) := by grind
  have nn := sq_nonneg (u-v)
  have z' : 0 ≤ t*t-u*v := by grind
  have nz := Rat.mul_nonneg (Rat.mul_nonneg nx ny) z'
  have key : 1 + (x+y)*m - pairValue x y u v t =
      (x*m-x*u) + (y*m-y*v) + x*y*(t*t-u*v) := by unfold pairValue; grind
  refine ⟨by grind,fun eqv => ?_⟩
  have zz : x*y*(t*t-u*v) = 0 := by grind
  have zt := (Rat.mul_eq_zero.mp zz).resolve_left (Rat.ne_of_gt (Rat.mul_pos hx hy))
  have zs : (2*e*t - (u+v))*(2*e*t + (u+v)) = 0 := by grind
  rcases Rat.mul_eq_zero.mp zs with h|h <;> grind

def Twin (C : Matrix α α) (a : Rat) (I : List α) (i j : α) :=
  ∃ e : Rat, e * e = 1 ∧ a = e*C i j ∧ ∀ k ∈ I, C k i = e * C k j

def Large (C : Matrix α α) (a : Rat) (i j : α) :=
  ∃ e : Rat, e * e = 1 ∧ a ≤ e*C i j

theorem merge_bound {C : Matrix α α} (s : Symmetric C) {w : α → Rat}
    {P : List α} {i j : α} (d : (P ++ [i,j]).Nodup)
    (h : ∀ k ∈ P ++ [i,j], 0 < w k) (p : PD (shifted w C) (P ++ [i,j]))
    {a : Rat} (di : C i i = a) (dj : C j j = a) (bad : Large C a i j)
    {m : Rat} (hm : 0 ≤ m) (hu : sweep w C P i i ≤ m) (hv : sweep w C P j j ≤ m) :
    weighted w C (P ++ [i,j]) ≤ weighted w C P * (1 + (w i + w j)*m) ∧
    (weighted w C (P ++ [i,j]) = weighted w C P * (1 + (w i + w j)*m) →
      Twin C a (P ++ [i,j]) i j) := by
  obtain ⟨e,he,b⟩ := bad
  let D := sweep w C P
  have ss := s.sweep w P
  have hp := p.append_left
  have pre := weighted_pos (fun k hk => h k (List.mem_append_left _ hk)) hp
  have post := (pd_sweep d hp).mp p
  have q : ∀ k ∈ [i,j], 0 < 1 + w k * D k k := by
    intro k hk
    have hk' := h k (List.mem_append_right _ hk)
    have t := Rat.mul_pos hk' (post.diagonal (ss.shifted w) hk)
    rw [shifted_self, Rat.mul_add, Rat.mul_inv_cancel _ (Rat.ne_of_gt hk')] at t
    exact t
  have dn := List.nodup_append.mp d
  have ne : i ≠ j := by simpa using dn.2.1
  have hi := h i (by simp)
  have hj := h j (by simp)
  obtain ⟨cs,ct⟩ := contrast_sweep s he dn.1 hp i j
  change contrast D e i j ≤ _ at cs
  have zz : contrast C e i j ≤ 0 := by
    unfold contrast
    rw [di,dj, Rat.mul_assoc]
    grind
  have uv : D i i + D j j ≤ 2*e*D i j := by unfold contrast at cs; unfold contrast at zz; grind
  obtain ⟨le,tie⟩ := pair_transfer hi hj (q i (by simp)) (q j (by simp)) hm hu hv he uv
  rw [weighted_sweep d p,weighted_pair ss ne hi hj]
  refine ⟨Rat.mul_le_mul_of_nonneg_left le (Rat.le_of_lt pre),fun eq => ?_⟩
  have pair : pairValue (w i) (w j) (D i i) (D j j) (D i j) = 1 + (w i + w j)*m := by
    exact Rat.le_antisymm le (Rat.le_of_mul_le_mul_left (Rat.le_iff_eq_or_lt.mpr (.inr eq.symm)) pre)
  have zero : contrast D e i j = 0 := by unfold contrast; rw [tie pair,Rat.sub_self]
  have zc : contrast C e i j = 0 := by grind
  have edge : a = e*C i j := by
    unfold contrast at zc
    rw [di,dj,Rat.mul_assoc] at zc
    grind
  refine ⟨e,he,edge,fun k hk => ?_⟩
  rcases List.mem_append.mp hk with t|t
  · exact ct (zero.trans zc.symm) k t
  simp at t
  rcases t with t|t <;> subst k
  · exact di.trans edge
  · rw [s j i,dj,edge]; grind

end FJ.MaxDet
