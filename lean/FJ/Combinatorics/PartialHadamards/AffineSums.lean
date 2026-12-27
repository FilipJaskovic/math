import FJ.Combinatorics.PartialHadamards.AffineBasic

/-!
# Integer line sums

The scalar product with an incidence vector is the integer sum on the line.
The partition and single-intersection rules thus give exact identities
before reduction modulo the coefficient modulus.
-/

namespace FJ.Combinatorics.PartialHadamards.Affine

open FJ.Lattices.LongShadows

variable {α : Type} {m r ν : Nat}

theorem sum_filter (l : List α) (P : α → Prop) [DecidablePred P] (F : α → Int) :
    sumListInt ((l.filter fun x => decide (P x)).map F) =
      sumListInt (l.map fun x => if P x then F x else 0) := by
  induction l with
  | nil => rfl
  | cons x l ih => by_cases h : P x <;> simp [h, ih]

theorem sum_const (l : List α) (c : Int) :
    sumListInt (l.map fun _ => c) = (l.length : Int) * c := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, sumListInt_cons, ih, List.length_cons]; grind

theorem sum_nonneg (l : List α) (f : α → Int) (hf : ∀ i ∈ l, 0 ≤ f i) :
    0 ≤ sumListInt (l.map f) := by
  induction l with
  | nil => exact Int.le_refl _
  | cons x l ih =>
    rw [List.map_cons, sumListInt_cons]
    exact Int.add_nonneg (hf x List.mem_cons_self) (ih (fun i hi => hf i (List.mem_cons_of_mem _ hi)))

theorem sum_mono (l : List α) {f g : α → Int} (h : ∀ i ∈ l, f i ≤ g i) :
    sumListInt (l.map f) ≤ sumListInt (l.map g) := by
  have hn := sum_nonneg l (fun i => g i - f i) (fun i hi => Int.sub_nonneg.mpr (h i hi))
  rw [sumListInt_map_sub] at hn
  omega

theorem sum_zero_forces {l : List α} {f : α → Int} (hf : ∀ i ∈ l, 0 ≤ f i)
    (hs : sumListInt (l.map f) = 0) : ∀ i ∈ l, f i = 0 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons, sumListInt_cons] at hs
    have h₀ := hf x List.mem_cons_self
    have h₁ := fun i hi => hf i (List.mem_cons_of_mem _ hi)
    have h₂ := sum_nonneg l f h₁
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · omega
    · exact ih h₁ (by omega) i hi

theorem sum_equal_forces {l : List α} {f g : α → Int} (hf : ∀ i ∈ l, f i ≤ g i)
    (hs : sumListInt (l.map f) = sumListInt (l.map g)) : ∀ i ∈ l, f i = g i := by
  have h₀ : sumListInt (l.map fun i => g i - f i) = 0 := by rw [sumListInt_map_sub, hs]; omega
  intro i hi
  have := sum_zero_forces (fun j hj => Int.sub_nonneg.mpr (hf j hj)) h₀ i hi
  omega

theorem sum_dvd (l : List α) (f : α → Int) {d : Int} (h : ∀ i ∈ l, d ∣ f i) :
    d ∣ sumListInt (l.map f) := by
  induction l with
  | nil => exact Int.dvd_zero _
  | cons x l ih =>
    rw [List.map_cons, sumListInt_cons]
    exact Int.dvd_add (h x List.mem_cons_self) (ih (fun i hi => h i (List.mem_cons_of_mem _ hi)))

theorem sum_list_dot (l : List α) (f : α → IntVec ν) (x : IntVec ν) :
    dotI (fun i => sumListInt (l.map fun a => f a i)) x = sumListInt (l.map fun a => dotI (f a) x) := by
  unfold dotI sumFinInt
  simp only [← sumListInt_map_mul_right]
  exact sumListInt_map_swap _ _ (fun i a => f a i * x i)

namespace Params

variable (A : Params m r ν)

theorem inf_iff (i : Fin ν) : i = A.inf ↔ i.val = 0 := ⟨fun h => h ▸ rfl, fun h => Fin.ext h⟩

theorem plane_eq : plane ν = subInt (ones ν) (unitInt A.inf) := by
  funext i; simp only [plane, subInt, ones, unitInt, A.inf_iff]
  split <;> rfl

theorem dot_plane (x : IntVec ν) : dotI x (plane ν) = sumFinInt x - x A.inf := by
  rw [A.plane_eq, dotI_sub_right, dotI_ones_right, dotI_unit_right]

include A in
theorem sum_plane : sumFinInt (plane ν) = (r : Int) * r := by
  rw [A.plane_eq]
  unfold subInt
  rw [sumFinInt_sub, sum_ones, sum_unit, A.width, Int.natCast_add, Int.natCast_mul]
  omega

end Params

namespace Parallel

variable (e : Parallel r ν)

theorem lineSum_dot (t : Fin r) (x : IntVec ν) : e.lineSum t x = dotI x (e.inc t) := by
  unfold lineSum points fiber
  rw [sum_filter]
  apply sumFinInt_congr
  intro i; unfold inc; split <;> simp

theorem lineSum_add (t : Fin r) (x y : IntVec ν) :
    e.lineSum t (addInt x y) = e.lineSum t x + e.lineSum t y :=
  sumListInt_map_add _ _ _

theorem lineSum_sub (t : Fin r) (x y : IntVec ν) :
    e.lineSum t (subInt x y) = e.lineSum t x - e.lineSum t y :=
  sumListInt_map_sub _ _ _

theorem lineSum_smul (t : Fin r) (k : Int) (x : IntVec ν) :
    e.lineSum t (smulInt k x) = k * e.lineSum t x :=
  sumListInt_map_mul_left _ _ _

theorem lineSum_unit (t : Fin r) (i : Fin ν) : e.lineSum t (unitInt i) = e.inc t i := by
  rw [lineSum_dot, dotI_unit_left]

theorem lineSum_const (t : Fin r) {x : IntVec ν} {c : Int}
    (h : ∀ i ∈ e.points t, x i = c) : e.lineSum t x = (r : Int) * c := by
  rw [lineSum, sumListInt_map_congr _ (g := fun _ => c) h, sum_const, e.points_length]

theorem lineSum_ones (t : Fin r) : e.lineSum t (ones ν) = r :=
  (e.lineSum_const t (c := 1) (fun _ _ => rfl)).trans (Int.mul_one _)

theorem lineSum_plane (t : Fin r) : e.lineSum t (plane ν) = r := by
  apply Eq.trans (e.lineSum_const t (c := 1) ?_) (Int.mul_one _)
  intro i hi
  exact if_neg (e.mem_points.mp hi).1

theorem inc_of_mem {t : Fin r} {i : Fin ν} (hi : i ∈ e.points t) : e.inc t i = 1 :=
  if_pos (e.mem_points.mp hi)

theorem inc_of_not_mem {t : Fin r} {i : Fin ν} (hi : i ∉ e.points t) : e.inc t i = 0 :=
  if_neg (fun h => hi (e.mem_points.mpr h))

theorem inc_eq {i : Fin ν} (hi : i.val ≠ 0) (t : Fin r) :
    e.inc t i = if e.idx i = t then 1 else 0 := by simp [inc, hi]

theorem lineSum_inc (t u : Fin r) :
    e.lineSum t (e.inc u) = (r : Int) * (if t = u then 1 else 0) := by
  apply e.lineSum_const
  intro i hi
  obtain ⟨hi₀, hi'⟩ := e.mem_points.mp hi
  rw [e.inc_eq hi₀, hi']

theorem Cross.lineSum {f g : Parallel r ν} (h : f.Cross g) (t u : Fin r) :
    f.lineSum t (g.inc u) = 1 := by
  obtain ⟨i, hi, hi', hu⟩ := h t u
  unfold Parallel.lineSum
  rw [sumListInt_map_congr _ (g := fun j => if j = i then 1 else 0) (by
    intro j hj
    by_cases hji : j = i
    · subst j; rw [g.inc_of_mem hi', if_pos rfl]
    · rw [g.inc_of_not_mem (fun hj' => hji (hu j hj hj')), if_neg hji])]
  rw [sumListInt_map_single _ (f.points_nodup t) i (fun _ => 1), if_pos hi]

theorem sum_inc (t : Fin r) : sumFinInt (e.inc t) = r := by
  rw [← dotI_ones_left, ← e.lineSum_dot, e.lineSum_ones]

theorem inc_partition (i : Fin ν) :
    sumFinInt (fun t => e.inc t i) = plane ν i := by
  by_cases h : i.val = 0
  · rw [sumFinInt_zero _ (fun _ => by simp [inc, h])]
    simp [plane, h]
  · rw [sumFinInt_congr (g := fun t => if t = e.idx i then 1 else 0) (fun t => by
      rw [e.inc_eq h]; simp only [eq_comm (a := t)]), sumFinInt_single (e.idx i) (fun _ => 1)]
    simp [plane, h]

theorem sum_lines (x : IntVec ν) :
    sumFinInt (fun t => e.lineSum t x) = dotI x (plane ν) := by
  simp only [lineSum_dot, dotI]
  rw [sumFinInt_swap]
  apply sumFinInt_congr
  intro i
  rw [sumFinInt_mul_left, e.inc_partition]

theorem lineSum_ell (t u : Fin r) :
    e.lineSum t (e.ell u) = (r : Int) * (if t = u then 1 else 0) + (r : Int) * r := by
  rw [ell, lineSum_add, lineSum_smul, lineSum_inc, lineSum_plane]

theorem Cross.lineSum_ell {f g : Parallel r ν} (h : f.Cross g) (t u : Fin r) :
    f.lineSum t (g.ell u) = 1 + (r : Int) * r := by
  rw [ell, Parallel.lineSum_add, Parallel.lineSum_smul, h.lineSum, Parallel.lineSum_plane]

theorem sum_ell (A : Params m r ν) (t : Fin r) :
    sumFinInt (e.ell t) = (r : Int) * (1 + (r : Int) * r) := by
  unfold ell addInt smulInt
  rw [sumFinInt_add, sumFinInt_mul_left, e.sum_inc, A.sum_plane]
  grind

end Parallel
end FJ.Combinatorics.PartialHadamards.Affine
