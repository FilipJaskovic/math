import FJ.Combinatorics.MaximalDeterminants.TwoExceptional

/-! Elementary support counts for integral symmetric errors. -/

namespace FJ.MaxDet.Band

variable {α β : Type} {I K T : List α} {J : List β} {H : Matrix α β}
  {A : Matrix α α} {n : Rat}

def quiet (T : List α) (A : Matrix α α) := T.filter (fun i => decide (rowCost T A i = 0))
def noisy (T : List α) (A : Matrix α α) := T.filter (fun i => !decide (rowCost T A i = 0))

@[simp] theorem mem_quiet {i : α} : i ∈ quiet T A ↔ i ∈ T ∧ rowCost T A i = 0 := by simp [quiet]
@[simp] theorem mem_noisy {i : α} : i ∈ noisy T A ↔ i ∈ T ∧ rowCost T A i ≠ 0 := by simp [noisy]

theorem quiet_perm (T : List α) (A : Matrix α α) : (quiet T A ++ noisy T A).Perm T :=
  List.filter_append_perm _ _

theorem quiet_zero {i k : α} (hi : i ∈ quiet T A) (hk : k ∈ T) : A i k = 0 :=
  dot_zero (mem_quiet.mp hi).2 k hk

theorem symmetric_half (s : Symmetric A) (z : ∀ i ∈ T, A i i = 0)
    (u : ∀ i ∈ T, ∀ k ∈ T, Integral (A i k)) :
    Integral (energy T T A/2) := by
  induction T with
  | nil => rw [energy_sum,total_nil,show (0 : Rat)/2 = 0 by grind]; exact Integral.zero
  | cons i T ih =>
    have t : Integral (dot T (A i) (A i)) := integral_sum fun k hk =>
      let v := u i (by simp) k (by simp [hk])
      v.mul v
    have e := t.add (ih (fun _ hi => z _ (by simp [hi])) (fun _ hi _ hk =>
      u _ (by simp [hi]) _ (by simp [hk])))
    rw [energy_cons,s.transposed,z i (by simp)]
    rwa [show ((0 : Rat)*0 + (dot T (A i) (A i) + dot T (A i) (A i)) + energy T T A)/2 =
      dot T (A i) (A i)+energy T T A/2 by grind]

theorem noisy_le (u : ∀ i ∈ T, ∀ k ∈ T, Integral (A i k)) :
    ((noisy T A).length : Rat) ≤ energy T T A := by
  have v (i : α) (hi : i ∈ noisy T A) : 1 ≤ rowCost T A i := by
    obtain ⟨hi,h⟩ := mem_noisy.mp hi
    have q := Rat.lt_of_le_of_ne (cost_nonneg T A i) (Ne.symm h)
    obtain ⟨k,hk,p⟩ := cost_neighbor q
    exact Rat.le_trans ((u i hi k hk).unit_gap p) (term_le_total (fun _ _ => sq_nonneg _) hk)
  have f := total_mono v
  rw [total_const,Rat.mul_one] at f
  rw [← cost_sum,← total_perm (quiet_perm T A),total_append]
  have := total_nonneg (l := quiet T A) (f := rowCost T A) (fun _ _ => cost_nonneg _ _ _)
  grind

theorem energy_support (T : List α) (A : Matrix α α)
    (u : ∀ i ∈ T, ∀ k ∈ T, Integral (A i k)) : energy T T (supp A) ≤ energy T T A := by
  apply total_mono
  intro i hi
  apply total_mono
  intro k hk
  change supp A i k * supp A i k ≤ A i k * A i k
  rw [supp_sq,supp]
  split
  · exact sq_nonneg _
  next h => exact (u i hi k hk).unit_gap h

variable [DecidableEq α]

theorem Split.int_ord (t : Split I J H K T) (g : Shape I J H n) :
    ∀ i ∈ T, ∀ k ∈ T, Integral (quarter J H n i k) :=
  fun _ hi _ hk => g.aligned (t.right hi) (t.right hk) (t.second _ hi _ hk)

theorem Split.ord_two (t : Split I J H K T) (g : Shape I J H n) (h : High I J H n)
    (k : K.length = 2) : FJ.MaxDet.energy T T (quarter J H n) ≤ 4 := by
  have y := t.two_error g h k
  have w : FJ.MaxDet.energy T T (dev J H n) = 16*FJ.MaxDet.energy T T (quarter J H n) :=
    quarter_energy T J H n
  have b := symmetric_half (quarter_symm J H n)
    (fun _ hi => g.quarter_zero (t.right hi)) (t.int_ord g)
  obtain ⟨z,e⟩ := b
  have u : z < 3 := Rat.intCast_lt_intCast.mp (by rw [Rat.intCast_ofNat]; grind)
  have v := Rat.intCast_le_intCast.mpr (show z ≤ 2 by omega)
  rw [Rat.intCast_ofNat] at v; grind

end FJ.MaxDet.Band
