import FJ.Combinatorics.MaximalDeterminants.PredictionEnergy

/-! Discarding heavy rows or columns by an elementary first-moment bound. -/

namespace FJ.MaxDet

variable {α β : Type} {I : List α} {J : List β} {A : Matrix α β}
  {n b c : Rat}

theorem trim {f : α → Rat} (d : I.Nodup) (p : 0 < n) (q : 0 ≤ c)
    (a : ∀ i ∈ I, 0 ≤ f i) (h : total I f ≤ n*c) :
    ∃ U : List α, 1000*(U.length : Rat) ≤ n ∧
      ∀ i ∈ I, i ∉ U → f i ≤ 1000*c := by
  let U := I.filter fun i => decide (1000*c < f i)
  by_cases z : c = 0
  · have t : total I f = 0 := by have := total_nonneg a; rw [z,Rat.mul_zero] at h; grind
    exact ⟨[],by simp; grind,fun i hi _ => by rw [(total_zero_iff a).mp t i hi,z]; grind⟩
  refine ⟨U,?_,fun i hi e => by simp [U,hi] at e; grind⟩
  have t := total_subset (K := U) (d.filter _) (fun _ hi => (List.mem_filter.mp hi).1) a
  have g : total U (fun _ => 1000*c) ≤ total U f :=
    total_mono fun i hi => Rat.le_of_lt (of_decide_eq_true (List.mem_filter.mp hi).2)
  rw [total_const] at g
  have v := Rat.le_trans g (Rat.le_trans t h)
  exact Rat.le_of_mul_le_mul_right (by grind) (show 0 < c by grind)

theorem trim_rows (d : I.Nodup) (p : 0 < n) (q : 0 ≤ c) (h : energy I J A ≤ n*c) :
    ∃ U : List α, 1000*(U.length : Rat) ≤ n ∧
      ∀ i ∈ I, i ∉ U → gram J A i i ≤ 1000*c :=
  trim d p q (fun _ _ => dot_nonneg _ _) h

theorem trim_columns (d : J.Nodup) (p : 0 < n) (q : 0 ≤ c) (h : energy I J A ≤ n*c) :
    ∃ V : List β, 1000*(V.length : Rat) ≤ n ∧
      ∀ j ∈ J, j ∉ V → gram I (transpose A) j j ≤ 1000*c :=
  trim_rows d p q (by rw [← energy_transpose]; exact h)

theorem abs_square {x : Rat} (p : 0 ≤ b) (h : x*x ≤ b*b) : AbsLe x b :=
  ⟨by have := sq_le (a := -x) (by grind) p; grind,sq_le h p⟩

theorem abs_mm {γ : Type} {B : Matrix β γ} {i : α} {j : γ} {a : Rat} (p : 0 ≤ a)
    (x : gram J A i i ≤ b) (y : gram J (transpose B) j j ≤ c) (z : b*c ≤ a*a) :
    AbsLe (mm J A B i j) a := by
  exact abs_square p (Rat.le_trans (cauchy_dot J (A i) (transpose B j))
    (Rat.le_trans (mul_mono (dot_nonneg _ _) (dot_nonneg _ _) x y) z))

theorem row_entry_le {i : α} {j : β} (hj : j ∈ J) :
    A i j*A i j ≤ gram J A i i :=
  term_le_total (f := fun l => A i l*A i l) (fun _ _ => sq_nonneg _) hj

end FJ.MaxDet
