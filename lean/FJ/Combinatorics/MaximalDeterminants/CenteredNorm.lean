import FJ.Combinatorics.MaximalDeterminants.Centering

/-! Exact trace and norm formulas after centering on both sides. -/

namespace FJ.MaxDet

variable {α β γ : Type} {I : List α} {J : List β} {Z : Matrix α β}
  {R : Rat} {A : Matrix α α}

def sandwich (I : List α) (Z : Matrix α β) (A : Matrix α α) :=
  mm I (transpose Z) (mm I A Z)

theorem sandwich_symm (s : Symmetric A) (I : List α) (Z : Matrix α β) :
    Symmetric (sandwich I Z A) := by
  have t : transpose (sandwich I Z A) = sandwich I Z A := by
    unfold sandwich
    rw [mm_transpose,mm_transpose,mm_assoc,s.transposed]
    rfl
  exact fun i j => congrArg (fun M => M j i) t

variable [DecidableEq α]

theorem Centered.gain_eq (g : Centered I J Z R) (x : α → Rat) :
    gain I J Z x = dot I x x - R⁻¹*(total I x*total I x) := by
  have e (i : α) (hi : i ∈ I) : mv I (gram J Z) x i = x i - R⁻¹*total I x := by
    rw [mv,dot,← total_δ g.rows hi x,← mul_total,← total_sub]
    apply total_congr
    intro j hj
    rw [g.gramEq i hi j hj]; grind
  rw [← form_gram,form,dot_congr e (fun _ _ => rfl),dot_sub,dot,dot,mul_total]
  grind

theorem Centered.energy_eq (g : Centered I J Z R) (K : List γ) (M : Matrix γ α) :
    energy K J (mm I M Z) =
      energy K I M - R⁻¹ * dot K (rowSum I M) (rowSum I M) := by
  rw [energy,tr,energy,tr,dot,← mul_total,← total_sub]
  apply total_congr
  intro i _
  have f : mm I M Z i = mv I (transpose Z) (M i) := by
    funext j
    rw [mv,dot_comm]; rfl
  rw [gram_at,f]
  exact g.gain_eq (M i)

theorem Centered.contracts (g : Centered I J Z R) (K : List γ) (M : Matrix γ α) :
    energy K J (mm I M Z) ≤ energy K I M := by
  rw [g.energy_eq]
  have := Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr g.pos)) (dot_nonneg K (rowSum I M))
  grind

theorem Centered.trace (g : Centered I J Z R) (A : Matrix α α) :
    tr J (sandwich I Z A) = tr I A - R⁻¹*total I (rowSum I A) := by
  rw [sandwich,tr_mm,mm_assoc,tr,tr,← mul_total,← total_sub]
  apply total_congr
  intro i hi
  rw [mm,← total_δ g.rows hi (A i),rowSum,← mul_total,← total_sub]
  apply total_congr
  intro j hj
  rw [show mm J Z (transpose Z) j i = _ from g.gramEq j hj i hi,δ_symm j i]; grind

theorem Centered.double (g : Centered I J Z R) (s : Symmetric A) :
    energy J J (sandwich I Z A) =
      energy I I A - 2*R⁻¹*dot I (rowSum I A) (rowSum I A)
        + R⁻¹*R⁻¹*(total I (rowSum I A)*total I (rowSum I A)) := by
  have h : rowSum I (transpose (mm I A Z)) = mv I (transpose Z) (rowSum I A) := by
    funext j
    unfold rowSum transpose mm mv dot
    rw [total_comm]
    simp only [total_mul]
    apply total_congr; intro k _; rw [total_congr (fun i _ => s i k),Rat.mul_comm]
  have e : sandwich I Z A = mm I (transpose (mm I A Z)) Z := by
    rw [mm_transpose,s.transposed,mm_assoc]; rfl
  rw [e,g.energy_eq,← energy_transpose,g.energy_eq,h]
  have z := g.gain_eq (rowSum I A)
  unfold gain at z
  rw [z]; grind

theorem Centered.smaller (g : Centered I J Z R) (s : Symmetric A) :
    energy J J (sandwich I Z A) ≤ energy I I A := by
  have e : sandwich I Z A = mm I (transpose (mm I A Z)) Z := by
    rw [mm_transpose,s.transposed,mm_assoc]; rfl
  rw [e]
  refine Rat.le_trans (g.contracts _ _) ?_
  rw [← energy_transpose]
  exact g.contracts _ _

end FJ.MaxDet
