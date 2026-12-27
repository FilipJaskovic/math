import FJ.Combinatorics.MaximalDeterminants.Perpendicular

/-! Excluding all remaining edges in the ordinary block. -/

namespace FJ.MaxDet.Band

variable {α β : Type} [DecidableEq α] {I K T : List α} {J : List β} {H : Matrix α β}
  {n : Rat}

theorem Split.ordinary_orthogonal (t : Split I J H K T) (g : Shape I J H n) :
    Hadamard (quiet T (quarter J H n)) J H := by
  refine ⟨fun _ hi => g.signs _ (t.right (mem_quiet.mp hi).1),?_⟩
  intro i hi k hk
  rw [g.gram_decomp,quiet_zero hi (mem_quiet.mp hk).1,g.size]; grind

theorem Split.perp (t : Split I J H K T) (g : Shape I J H n) {i : α}
    (hi : i ∈ noisy T (quarter J H n)) :
    Perpendicular (quiet T (quarter J H n)) J H (H i) := by
  obtain ⟨b,v⟩ := mem_noisy.mp hi
  refine ⟨g.signs _ (t.right b),?_⟩
  intro j hj
  have ne : j ≠ i := by intro e; subst j; exact v (mem_quiet.mp hj).2
  rw [← gram_at,g.gram_decomp,δ_zero ne,quiet_zero hj b]; grind

theorem small_six {h : Nat} (a : 2 ≤ h) (b : h ≤ 6) (p : 1024 ≤ n) :
    8*(h:Rat)^h < n*4^(h-1) := by
  have u := Rat.mul_le_mul_of_nonneg_right p
    (Rat.pow_nonneg (n := h-1) (show (0 : Rat) ≤ 4 by decide))
  have g : 8*(h:Rat)^h < 1024*4^(h-1) := by
    rcases (show h = 2 ∨ h = 3 ∨ h = 4 ∨ h = 5 ∨ h = 6 by omega)
      with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  grind

theorem Split.two_orthogonal [DecidableEq β] (t : Split I J H K T) (g : Shape I J H n)
    (h : High I J H n) (k : K.length = 2) : Hadamard T J H := by
  let A := quarter J H n
  let D := noisy T A
  let U := quiet T A
  have a : FJ.MaxDet.energy T T A ≤ 4 := t.ord_two g h k
  have d : D.length ≤ 4 := by
    apply Rat.natCast_le_natCast.mp; rw [Rat.natCast_ofNat]
    exact Rat.le_trans (noisy_le (t.int_ord g)) a
  have r : U.length + (2+D.length) = J.length := by
    have e : (U++D).length = T.length := (quiet_perm T A).length_eq
    have w := t.perm.length_eq
    rw [List.length_append,g.equal] at w
    rw [List.length_append] at e
    omega
  have m : U.Nodup := (t.nodup g).2.1.filter _
  refine ⟨fun _ hi => g.signs _ (t.right hi),?_⟩
  intro i hi j hj
  by_cases f : A i j = 0
  · rw [g.gram_decomp,g.size,show quarter J H n i j = 0 from f]; grind
  have w : A j i ≠ 0 := by unfold A; rwa [quarter_symm J H n j i]
  have y : i ∈ D := mem_noisy.mpr ⟨hi,Rat.ne_of_gt (dot_pos hj f)⟩
  have z : j ∈ D := mem_noisy.mpr ⟨hj,Rat.ne_of_gt (dot_pos hi w)⟩
  have ne : i ≠ j := by intro u; subst j; exact f (g.quarter_zero (t.right hi))
  have q : dot J (H i) (H j) = 4*A i j := by
    rw [← gram_at,g.gram_decomp,δ_zero ne,Rat.mul_zero,Rat.zero_add]
  have b : AbsLe (dot J (H i) (H j)) 8 := by
    have l := term_le_total (l := T) (f := rowCost T A) (fun _ _ => cost_nonneg _ _ _) hi
    have u := term_le_total (l := T) (f := fun k => A i k*A i k) (fun _ _ => sq_nonneg _) hj
    have e : A i j * A i j ≤ 4 := Rat.le_trans u (Rat.le_trans l a)
    have v := sq_le (a := A i j) (b := 2) (by grind) (by decide)
    have v' := sq_le (a := -A i j) (b := 2) (by grind) (by decide)
    unfold AbsLe; grind
  have c := (t.ordinary_orthogonal g).small_perp m g.cols (by omega : 0 < 2+D.length) r
    g.four (t.perp g y) (t.perp g z) (by rw [q]; grind) b
  rw [g.size] at c
  exact False.elim (Rat.not_le.mpr (small_six (by omega) (by omega) g.large) c)

end FJ.MaxDet.Band
