import FJ.Combinatorics.MaximalDeterminants.RepairRows

/-! Degree counts for the support of an integral matrix. -/

namespace FJ.MaxDet.Band

variable {α : Type} {T : List α} {A : Matrix α α} {i k : α}

def neighbors (T : List α) (A : Matrix α α) (i : α) := T.filter fun j => decide (A i j ≠ 0)
def degree (T : List α) (A : Matrix α α) (i : α) := (neighbors T A i).length

@[simp] theorem mem_neighbors : k ∈ neighbors T A i ↔ k ∈ T ∧ A i k ≠ 0 := by
  simp [neighbors]

theorem neighbors_sub (T : List α) (A : Matrix α α) (i : α) : neighbors T A i ⊆ T :=
  fun _ hk => (mem_neighbors.mp hk).1

theorem degree_positive (hi : i ∈ noisy T A) : 0 < degree T A i := by
  obtain ⟨_,v⟩ := mem_noisy.mp hi
  obtain ⟨k,hk,h⟩ := cost_neighbor (Rat.lt_of_le_of_ne (cost_nonneg _ _ _) (Ne.symm v))
  exact List.length_pos_of_mem (mem_neighbors.mpr ⟨hk,h⟩)

theorem neighbors_in (s : Symmetric A) (hi : i ∈ T) : neighbors T A i ⊆ noisy T A := by
  intro k hk
  obtain ⟨hk,v⟩ := mem_neighbors.mp hk
  exact mem_noisy.mpr ⟨hk,Rat.ne_of_gt (dot_pos hi (by rwa [s k i]))⟩

theorem degree_cost (d : T.Nodup) (u : ∀ i ∈ T, ∀ k ∈ T, Integral (A i k)) (hi : i ∈ T) :
    (degree T A i : Rat) ≤ rowCost T A i := by
  have t := total_subset (f := fun j => A i j*A i j) (d.filter _) (neighbors_sub T A i)
    (fun _ _ => sq_nonneg _)
  have f (j : α) (hj : j ∈ neighbors T A i) : 1 ≤ A i j*A i j :=
    (u i hi j (mem_neighbors.mp hj).1).unit_gap (mem_neighbors.mp hj).2
  have v := total_mono f
  rw [total_const,Rat.mul_one] at v
  exact Rat.le_trans v t

theorem restrict_neighbors (T : List α) (A : Matrix α α) (i : α) (f : α → Rat) :
    total T (fun k => A i k*f k) = total (neighbors T A i) (fun k => A i k*f k) := by
  induction T with
  | nil => rfl
  | cons k T ih =>
    rw [total_cons,ih]
    by_cases v : A i k = 0
    · simp [neighbors,v,Rat.zero_add]
    simp [neighbors,v]

theorem count_minimum (d : T.Nodup) (u : ∀ i ∈ T, ∀ k ∈ T, Integral (A i k)) {a : Nat}
    (b : ∀ i ∈ noisy T A, a ≤ degree T A i) :
    (a : Rat)*(noisy T A).length ≤ energy T T A := by
  have p := total_mono (l := noisy T A) (f := fun _ => (a : Rat)) (g := rowCost T A)
    (fun i hi => Rat.le_trans (Rat.natCast_le_natCast.mpr (b i hi))
      (degree_cost d u (mem_noisy.mp hi).1))
  rw [total_const,Rat.mul_comm] at p
  exact Rat.le_trans p (total_subset (d.filter _) (fun _ hi => (mem_noisy.mp hi).1)
    (fun _ _ => cost_nonneg _ _ _))

theorem count_leaves [DecidableEq α] (d : T.Nodup) (s : Symmetric A)
    (u : ∀ i ∈ T, ∀ k ∈ T, Integral (A i k)) {r : α} (hr : r ∈ T)
    (c : ∀ i ∈ T, ∀ j, neighbors T A i = [j] → j = r) :
    2*((noisy T A).length : Rat) ≤ energy T T A + 2 := by
  let z := fun i => if rowCost T A i = 0 then (0 : Rat) else 2
  have v (i : α) (hi : i ∈ T) :
      z i ≤ rowCost T A i + A r i*A r i + δ r i*(2-rowCost T A i) := by
    have q := sq_nonneg (A r i)
    have p := cost_nonneg T A i
    by_cases eq : r = i
    · rw [eq,δ_self]; unfold z; have := sq_nonneg (A i i); split <;> grind
    rw [δ_zero eq,Rat.zero_mul,Rat.add_zero]
    by_cases a : rowCost T A i = 0
    · rw [show z i = 0 from if_pos a]; grind
    rw [show z i = 2 from if_neg a]
    have w := degree_cost d u hi
    have o := degree_positive (mem_noisy.mpr ⟨hi,a⟩)
    by_cases h : degree T A i = 1
    · obtain ⟨j,f⟩ := List.length_eq_one_iff.mp h
      have g := c i hi j f
      subst j
      have b : A i r ≠ 0 := (mem_neighbors.mp (show r ∈ neighbors T A i by simp [f])).2
      have e := (u i hi r hr).unit_gap b
      rw [s r i]
      rw [h,Rat.natCast_ofNat] at w
      grind
    have e := Rat.natCast_le_natCast.mpr (show 2 ≤ degree T A i by omega)
    rw [Rat.natCast_ofNat] at e; grind
  have f := total_mono v
  rw [total_add,total_add,cost_sum,total_δ d hr (fun i => 2-rowCost T A i),
    ← total_perm (quiet_perm T A) z,total_append] at f
  have a : ∀ i ∈ quiet T A, z i = 0 := fun _ hi => if_pos (mem_quiet.mp hi).2
  have b : ∀ i ∈ noisy T A, z i = 2 := fun _ hi => if_neg (mem_noisy.mp hi).2
  rw [total_congr a,total_congr b,total_const,total_const] at f
  unfold rowCost dot at f
  grind

end FJ.MaxDet.Band
