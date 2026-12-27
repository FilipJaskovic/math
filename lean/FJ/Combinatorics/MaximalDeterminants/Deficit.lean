import FJ.Combinatorics.MaximalDeterminants.Correlation

/-! Two directions of the determinant versus Gram-error comparison.
The estimates apply in every order. The normalization is by the square of
Hadamard's bound and the energy is the squared Frobenius norm. -/

namespace FJ.MaxDet

variable {α β : Type} [DecidableEq α] {I : List α} {J : List β} {A : Matrix α β}

def normalizedGram (J : List β) (A : Matrix α β) : Matrix α α :=
  fun i j => (J.length : Rat)⁻¹ * gram J A i j

def normalizedError (J : List β) (A : Matrix α β) := subM (normalizedGram J A) δ
def deficit (I : List α) (J : List β) (A : Matrix α β) :=
  1 - det (normalizedGram J A) I

omit [DecidableEq α] in
theorem normalized_det (e : J.Nodup) (l : I.length = J.length) (A : Matrix α β) :
    det (normalizedGram J A) I =
    ((J.length : Rat)⁻¹)^I.length * (minor A I J * minor A I J) := by
  rw [← gram_det e _ _ l]; unfold det normalizedGram; rw [scale_const]

omit [DecidableEq α] in
theorem normalized_symm (J : List β) (A : Matrix α β) : Symmetric (normalizedGram J A) :=
  fun i j => congrArg (_ * ·) (gram_symm J A i j)

omit [DecidableEq α] in
theorem normalized_diag (g : Signs A I J) (p : 0 < J.length) :
    ∀ i ∈ I, normalizedGram J A i i = 1 := by
  intro i hi
  rw [normalizedGram,g.diag hi,Rat.inv_mul_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr p))]

omit [DecidableEq α] in
theorem normalized_pd {J : List β} {A : Matrix α β} {I : List α}
    (p : 0 < J.length) (z : det (normalizedGram J A) I ≠ 0) : PD (normalizedGram J A) I := by
  have g : PD (gram J A) I := by
    apply gram_PD; intro t
    unfold det normalizedGram at z; rw [scale_const] at z
    exact z (Rat.mul_eq_zero.mpr (.inr t))
  have s (c : Rat) (h : 0 < c) (M : Matrix α α) (L : List α) (r : PD M L) :
      PD (fun i j => c * M i j) L := by
    induction L generalizing M with
    | nil => trivial
    | cons i L ih =>
      rw [pd_cons] at r ⊢
      refine ⟨Rat.mul_pos h r.1,(ih _ r.2).congr ?_⟩
      intro j _ k _
      have u := r.1
      unfold schur; grind
  exact s _ (Rat.inv_pos.mpr (Rat.natCast_pos.mpr p)) _ _ g

theorem normalized_energy (I : List α) (J : List β) (A : Matrix α β) (p : 0 < J.length) :
    energy I I (normalizedError J A) * (J.length * (J.length : Rat)) =
    gramError I J A (fun _ => J.length) := by
  have h := Rat.natCast_pos.mpr p
  let n : Rat := J.length
  have t : subM (gram J A) (diag (fun _ => n)) =
      (fun i j => n * normalizedError J A i j) := by
    funext i j; unfold normalizedError normalizedGram subM diag n; grind
  rw [gramError,t,energy_scaled,Rat.mul_comm]

theorem Signs.deficit_small (g : Signs A I J) (d : I.Nodup) (p : 0 < J.length)
    (b : energy I I (normalizedError J A) ≤ 1/16) :
    deficit I J A ≤ 2*energy I I (normalizedError J A) := by
  have t := (determinant_step d b).2.1
  have e : tr I (normalizedError J A) = 0 := by
    rw [tr,total_congr (g := fun _ => 0) (fun i hi => by
      rw [normalizedError,subM,normalized_diag g p i hi,δ_self]; grind)]
    simp
  have a : addId (normalizedError J A) = normalizedGram J A := by
    funext i j; unfold addId addM normalizedError subM; grind
  rw [a,e] at t
  unfold deficit; grind

theorem Signs.deficit_lower (g : Signs A I J) (d : I.Nodup) (p : 0 < J.length) :
    let d₀ := deficit I J A
    energy I I (normalizedError J A) * ((1-d₀)*(1-d₀)) ≤ 3*d₀ := by
  let G := normalizedGram J A
  let x := det G I
  change energy I I (subM G δ) * ((1-(1-x))*(1-(1-x))) ≤ 3*(1-x)
  rw [show 1-(1-x) = x by grind]
  by_cases z : x = 0
  · rw [z]; grind
  have a := correlation_stability (normalized_pd p z) (normalized_symm _ _)
    d (normalized_diag g p) (c := 1/2) (by grind)
  have b := Rat.mul_le_mul_of_nonneg_right a (sq_nonneg x)
  refine Rat.le_trans b ?_
  change potential (1/2) (x⁻¹-1)*(x*x) ≤ 3*(1-x)
  rw [show potential (1/2) (x⁻¹-1)*(x*x) = 3*(1-x) by unfold potential; grind]
  exact Rat.le_refl

theorem Signs.deficit_barrier (g : Signs A I J) (d : I.Nodup) (p : 0 < J.length)
    {a : Rat} (b : a ≤ 1/8) (q : 4*a ≤ energy I I (normalizedError J A)) :
    a ≤ deficit I J A := by
  have z := g.deficit_lower d p
  let t := deficit I J A
  let F := energy I I (normalizedError J A)
  change F*((1-t)*(1-t)) ≤ 3*t at z
  by_cases h : a ≤ t
  · exact h
  have r : 7/8 ≤ 1-t := by grind
  have v := mul_mono (by grind) (by grind) r r
  have w := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans (show 3/4 ≤ (7/8 : Rat)*(7/8) by grind) v)
    (show 0 ≤ F from energy_nonneg _ _ _)
  have u := Rat.le_trans w z
  change 4*a ≤ F at q
  change a ≤ t; grind

end FJ.MaxDet
