import FJ.Combinatorics.MaximalDeterminants.Action

/-!
Two-sided determinant bounds from pivot products. For a matrix with positive
pivots p, use the inequalities 1−1/p ≤ log p ≤ p−1 in purely algebraic form.
-/

namespace FJ.MaxDet

variable {α β : Type} {I : List α}

theorem prod_le_one {f : α → Rat} (p : ∀ i ∈ I, 0 < f i) (h : ∀ i ∈ I, f i ≤ 1) :
    prod I f ≤ 1 := by
  induction I with
  | nil => exact Rat.le_refl
  | cons i I ih =>
    have t := ih (fun _ hx => p _ (List.mem_cons_of_mem _ hx)) (fun _ hx => h _ (List.mem_cons_of_mem _ hx))
    have z := Rat.mul_le_mul_of_nonneg_left t (Rat.le_of_lt (p i (by simp)))
    rw [Rat.mul_one] at z
    exact Rat.le_trans z (h i (by simp))

theorem amgm_unit (l : List Rat) (p : ∀ x ∈ l, 0 < x) (h : prod l id = 1) :
    0 ≤ total l (fun x => x-1) := by
  suffices ∀ n : Nat, l.length = n → 0 ≤ total l (fun x => x-1) from this l.length rfl
  intro n
  induction n using Nat.strongRecOn generalizing l with
  | ind n ih =>
    intro len
    by_cases b : ∃ x ∈ l, x < 1
    · obtain ⟨x,hx,a⟩ := b
      have t := List.perm_cons_erase hx
      have pl : ∀ y ∈ l.erase x, 0 < y := fun _ hy => p _ (List.mem_of_mem_erase hy)
      rw [prod_perm t,prod_cons,id] at h
      have xp := p x hx
      have g : ∃ y ∈ l.erase x, 1 < y := by
        apply Classical.byContradiction
        intro z
        have r := prod_le_one (f := id) pl (fun y hy => by
          have : ¬ 1 < y := fun ey => z ⟨y,hy,ey⟩
          change y ≤ 1; grind)
        have u := Rat.mul_le_mul_of_nonneg_left r (Rat.le_of_lt xp)
        rw [h,Rat.mul_one] at u; grind
      obtain ⟨y,hy,c⟩ := g
      have u := List.perm_cons_erase hy
      let k := (l.erase x).erase y
      have a1 : (x*y::k).length < n := by
        have f := (t.trans (.cons x u)).length_eq
        unfold k; simp only [List.length_cons] at *; omega
      have a2 : ∀ z ∈ x*y::k, 0 < z := List.forall_mem_cons.mpr
        ⟨Rat.mul_pos xp (pl y hy),fun _ hz => pl _ (List.mem_of_mem_erase hz)⟩
      rw [prod_perm u,prod_cons,id,← Rat.mul_assoc] at h
      have v := ih _ a1 _ a2 h rfl
      have w := Rat.mul_nonneg (show 0 ≤ 1-x by grind) (show 0 ≤ y-1 by grind)
      rw [total_perm t,total_cons,total_perm u,total_cons]
      rw [total_cons] at v
      unfold k at v
      rw [show (1-x)*(y-1) = x-1+(y-1)-(x*y-1) by grind] at w
      grind
    exact total_nonneg fun x hx => by have : ¬ x < 1 := fun q => b ⟨x,hx,q⟩; grind

theorem prod_reciprocal {f : α → Rat} (h : ∀ i ∈ I, 0 < f i) :
    prod I (fun i => (f i)⁻¹) = (prod I f)⁻¹ := by
  induction I with
  | nil => simp; decide +kernel
  | cons i I ih =>
    rw [prod_cons,prod_cons,ih (fun _ hi => h _ (List.mem_cons_of_mem _ hi)),Rat.inv_mul_rev,Rat.mul_comm]

theorem prod_tangent {f : α → Rat} (h : ∀ i ∈ I, 0 < f i) :
    1 + total I (fun i => 1-(f i)⁻¹) ≤ prod I f := by
  let l := prod I f :: I.map (fun i => (f i)⁻¹)
  have p : ∀ x ∈ l, 0 < x := by
    refine List.forall_mem_cons.mpr ⟨prod_pos h,?_⟩
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    exact Rat.inv_pos.mpr (h i hi)
  have e : prod l id = 1 := by
    simp only [l,prod_cons,prod_map,id,prod_reciprocal h]
    exact Rat.mul_inv_cancel _ (Rat.ne_of_gt (prod_pos h))
  have g := amgm_unit l p e
  simp only [l,total_cons,total_map,total_sub] at g
  rw [total_sub]; grind

theorem prod_inverse_tangent {f : α → Rat} (h : ∀ i ∈ I, 0 < f i) :
    1 - total I (fun i => f i - 1) ≤ (prod I f)⁻¹ := by
  have t := prod_tangent (f := fun i => (f i)⁻¹) (fun i hi => Rat.inv_pos.mpr (h i hi))
  simp only [Rat.inv_inv,prod_reciprocal h,total_sub] at t
  rw [total_sub]; grind

def pivots (A : Matrix α α) : List α → List Rat
  | [] => []
  | i::L => A i i :: pivots (schur A i i) L

def lowerSum (I : List α) (A : Matrix α α) := total (pivots A I) (fun p => 1-p⁻¹)
def upperSum (I : List α) (A : Matrix α α) := total (pivots A I) (fun p => p-1)

theorem PD.pivots_pos {A : Matrix α α} (d : PD A I) : ∀ x ∈ pivots A I, 0 < x := by
  induction I generalizing A with
  | nil => simp [pivots]
  | cons i I ih =>
    rw [pd_cons] at d
    rw [pivots]
    exact List.forall_mem_cons.mpr ⟨d.1,ih d.2⟩

theorem PD.pivot_product {A : Matrix α α} (d : PD A I) : prod (pivots A I) id = det A I := by
  induction I generalizing A with
  | nil => rfl
  | cons i I ih =>
    rw [pd_cons] at d
    rw [pivots,prod_cons,ih d.2,det,det,pivot _ _ _ _ _ (Rat.ne_of_gt d.1)]; rfl

theorem PD.tangent {A : Matrix α α} (d : PD A I) :
    1 + lowerSum I A ≤ det A I ∧ 1 - upperSum I A ≤ (det A I)⁻¹ := by
  rw [← d.pivot_product]
  exact ⟨prod_tangent (f := id) d.pivots_pos,prod_inverse_tangent (f := id) d.pivots_pos⟩

end FJ.MaxDet
