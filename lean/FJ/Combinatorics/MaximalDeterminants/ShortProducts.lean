import FJ.Combinatorics.MaximalDeterminants.ParityGroups

/-! No product of one or two distinct core lines can be constant away
from five exceptions. -/

namespace FJ.MaxDet.Design

variable {α β : Type}

theorem few_exceptions {I E : List α} [DecidableEq α] (d : I.Nodup) (e : E.Nodup)
    (u : E ⊆ I) (l : 12 ≤ I.length) (p : E.length ≤ 5) {s : Rat} (z : Sign s)
    {f : α → Rat} (v : ∀ i ∈ I, Sign (f i)) (b : Sign (total I f))
    (h : ∀ i ∈ I, i ∉ E → f i = s) : False := by
  let g := fun i => s*f i
  have t := total_perm (rest_perm d e u) g
  have q : ∀ i ∈ rest I E, g i = 1 := by
    intro i hi; obtain ⟨a,c⟩ := mem_rest.mp hi
    unfold g; rw [h i a c,z.square]
  rw [total_append,total_congr q,total_const,Rat.mul_one] at t
  have n : ∀ i ∈ E, (-1 : Rat) ≤ g i := by
    intro i hi; have a := z.mul (v i (u hi))
    unfold g; unfold Sign at a; grind
  have ge := total_mono n
  rw [total_const] at ge
  have a : Sign (total I g) := by unfold g; rw [mul_total]; exact z.mul b
  have k := rest_length d e u
  have y : (1 : Rat)+E.length < ((rest I E).length : Rat) := by
    have r := Rat.natCast_lt_natCast.mpr (show 1+E.length < (rest I E).length by omega)
    simpa only [Rat.natCast_add,Rat.natCast_ofNat] using r
  unfold Sign at a; grind

theorem short_product {I E : List α} [DecidableEq α] {J K : List β}
    (d : I.Nodup) (e : E.Nodup) (u : E ⊆ I) (l : 12 ≤ I.length) (p : E.length ≤ 5)
    (k : K.Nodup) (r : K ⊆ J) (n : K.length ≤ 2) {s : Rat} (z : Sign s)
    {A : Matrix β α} (g : Signs A J I) (b : ∀ i ∈ J, Sign (total I (A i)))
    (f : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Sign (gram I A i j))
    (h : ∀ i ∈ I, i ∉ E → prod K (fun j => A j i) = s) : K = [] := by
  cases K with
  | nil => rfl
  | cons i K =>
    have a := r (List.mem_cons_self (a := i) (l := K))
    cases K with
    | nil =>
      apply False.elim
      exact few_exceptions d e u l p z (g _ a) (b _ a)
        (fun j hj nj => by simpa only [prod_cons,prod_nil,Rat.mul_one] using h j hj nj)
    | cons j K =>
      have a' : j ∈ J := r (by simp)
      have t : K = [] := by apply List.eq_nil_of_length_eq_zero; simp only [List.length_cons] at n; omega
      subst K
      have q : i ≠ j := by simp at k; exact k
      apply False.elim
      exact few_exceptions d e u l p z (f := fun x => A i x*A j x)
        (fun x hx => (g i a x hx).mul (g j a' x hx)) (f i a j a' q)
        (fun v hv nv => by simpa only [prod_cons,prod_nil,Rat.mul_one] using h v hv nv)

variable [DecidableEq α] {I : List α} {B : Matrix α α}

theorem weak_products (h : SkewCore I B) (d : I.Nodup)
    (z : Rat) (s : Sign z) :
    let A := fun i j => z*signCore B i j
    Signs A I I ∧ (∀ i ∈ I, Sign (total I (A i))) ∧
    ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Sign (gram I A i j) := by
  dsimp only
  refine ⟨fun i hi j hj => s.mul (core_signs h i hi j hj),?_,?_⟩
  · intro i hi; rw [mul_total,core_rows h d hi]
    exact s.mul (.inr rfl)
  intro i hi j hj v
  have e : gram I (fun i j => z*signCore B i j) i j = gram I (signCore B) i j := by
    apply total_congr
    intro k _; unfold transpose; have := s.square; grind
  rw [e,core_gram h d hi hj,δ_zero v]; unfold Sign; grind

end FJ.MaxDet.Design
