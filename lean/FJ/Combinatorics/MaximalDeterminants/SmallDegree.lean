import FJ.Combinatorics.MaximalDeterminants.BandEnergy

/-! The least positive degree of a support graph and a bound for one entry. -/

namespace FJ.MaxDet.Band

variable {α β : Type} {I : List α} {J : List β} {H : Matrix α β} {n : Rat}
  {A : Matrix α α} {a c : Rat}

theorem gram_control (I : List α) (A : Matrix α α) (i j : α) :
    AbsLe (gram I A i j) ((rowCost I A i+rowCost I A j)/2) := by
  have t := dot_twice I (A i) (A j)
  rw [gram_at]
  unfold rowCost AbsLe; grind

theorem small_cost (h : Symmetric A) (p : 0 < energy I I A) (b : 0 < a)
    (u : ∀ i ∈ I, ∀ k ∈ I, A i k*A i k ≤ c)
    (g : c*energy I I A ≤ a*a) :
    ∃ i ∈ I, 0 < rowCost I A i ∧ rowCost I A i ≤ a := by
  apply Classical.byContradiction
  intro t
  have r : ∃ i ∈ I, 0 < rowCost I A i := by
    apply Classical.byContradiction
    intro z
    have q : ∀ i ∈ I, rowCost I A i ≤ 0 := by
      intro i hi; exact Rat.not_lt.mp fun n => z ⟨i,hi,n⟩
    have := total_mono q
    rw [cost_sum,total_const,Rat.mul_zero] at this; grind
  obtain ⟨i,hi,v⟩ := r
  have z : a < rowCost I A i := Rat.not_le.mp (fun e => t ⟨i,hi,v,e⟩)
  have f (k : α) (hk : k ∈ I) : a*(A i k*A i k) ≤ c*rowCost I A k := by
    have y := u i hi k hk
    have w := Rat.le_trans (sq_nonneg _) y
    by_cases q : A i k = 0
    · rw [q,Rat.mul_zero,Rat.mul_zero]; exact Rat.mul_nonneg w (cost_nonneg _ _ _)
    have m : 0 < rowCost I A k := dot_pos hi (by rw [h k i]; exact q)
    have j : a < rowCost I A k := Rat.not_le.mp (fun e => t ⟨k,hk,m,e⟩)
    rw [Rat.mul_comm c]
    exact mul_mono (Rat.le_of_lt b) (sq_nonneg _) (Rat.le_of_lt j) y
  have y := total_mono f
  rw [mul_total,mul_total,cost_sum] at y
  have v := Rat.mul_lt_mul_of_pos_left z b
  unfold rowCost dot at v; grind

theorem integral_clip {x : Rat} {m : Nat} (h : Integral x) (v : -(m+1 : Rat) < x)
    (w : x < m+1) : AbsLe x m := by
  obtain ⟨z,rfl⟩ := h
  have a : -((m : Int)+1) < z := by
    apply Rat.intCast_lt_intCast.mp
    rwa [Rat.intCast_neg,Rat.intCast_add,Rat.intCast_natCast,Rat.intCast_one]
  have b : z < (m : Int)+1 := by
    apply Rat.intCast_lt_intCast.mp
    rwa [Rat.intCast_add,Rat.intCast_natCast,Rat.intCast_one]
  have p := Rat.intCast_le_intCast.mpr (show -(m : Int) ≤ z by omega)
  have q := Rat.intCast_le_intCast.mpr (show z ≤ (m : Int) by omega)
  rw [Rat.intCast_neg,Rat.intCast_natCast] at p
  rw [Rat.intCast_natCast] at q
  exact ⟨p,q⟩

variable [DecidableEq α] [DecidableEq β]

theorem Both.from_two_costs (g : Both I J H n) {i j : α} (hi : i ∈ I) (hj : j ∈ I)
    {m : Nat} (e : energy I I (quarter J H n) +
      2*(rowCost I (quarter J H n) i+rowCost I (quarter J H n) j) < n*(m+1)) :
    AbsLe (quarter J H n i j) m := by
  have b := g.conjugate_bound hi hj
  have t := gram_control I (quarter J H n) i j
  dsimp only at b
  unfold AbsLe at b t
  apply integral_clip (g.quarter_integral g.rowU i hi j hj)
  · apply Rat.lt_of_mul_lt_mul_left _ (Rat.le_of_lt g.pos)
    grind
  apply Rat.lt_of_mul_lt_mul_left _ (Rat.le_of_lt g.pos)
  grind

end FJ.MaxDet.Band

namespace FJ.MaxDet.Band

variable {α β : Type} {I : List α} {A : Matrix α α} {t : Rat}

def supp (A : Matrix α β) : Matrix α β := fun i j => if A i j = 0 then 0 else 1

theorem supp_sq (A : Matrix α β) (i : α) (j : β) :
    supp A i j * supp A i j = supp A i j := by unfold supp; split <;> grind

theorem small_degree (s : Symmetric A) (p : 0 < energy I I A) (v : 0 ≤ t)
    (u : ∀ i ∈ I, ∀ k ∈ I, Integral (A i k)) (e : energy I I A ≤ t*t) :
    ∃ i ∈ I, 0 < rowCost I A i ∧ rowCost I (supp A) i ≤ t := by
  have b : Symmetric (supp A) := by intro i j; unfold supp; rw [s]
  have c : energy I I (supp A) ≤ energy I I A := by
    apply total_mono
    intro i hi
    apply total_mono
    intro k hk
    change supp A i k * supp A i k ≤ A i k * A i k
    rw [supp_sq,supp]
    split
    · exact sq_nonneg _
    next h => exact (u i hi k hk).unit_gap h
  have w : 0 < energy I I (supp A) := by
    apply Rat.not_le.mp
    intro z
    have r := Rat.le_antisymm z (energy_nonneg _ _ _)
    have h := (total_zero_iff (l := I) (fun i _ => cost_nonneg I (supp A) i)).mp r
    have a (i : α) (hi : i ∈ I) : rowCost I A i = 0 := by
      apply (total_zero_iff (l := I) (fun k _ => sq_nonneg (A i k))).mpr
      intro k hk
      have g := dot_zero (h i hi) k hk
      unfold supp at g; split at g <;> grind
    rw [← cost_sum,total_congr a] at p
    simp at p
  have y : 0 < t := by
    by_cases q : t = 0
    · rw [q] at e; grind
    grind
  have f : ∀ i ∈ I, ∀ k ∈ I, supp A i k * supp A i k ≤ 1 := by
    intro i _ k _
    rw [supp_sq,supp]; split <;> grind
  obtain ⟨i,hi,z,q⟩ := small_cost b w y f (by grind)
  refine ⟨i,hi,?_,q⟩
  apply Rat.not_le.mp
  intro r
  have h := dot_zero (Rat.le_antisymm r (cost_nonneg _ _ _))
  have a : ∀ k ∈ I, supp A i k * supp A i k = 0 := by
    intro k hk; simp [supp,h k hk]
  unfold rowCost dot at z
  rw [total_congr a] at z
  simp at z

end FJ.MaxDet.Band
