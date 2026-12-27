import FJ.Combinatorics.MaximalDeterminants.TangentBound

/-! A line of positive matrices and a polynomial trial matrix on it. -/

namespace FJ.MaxDet

variable {α : Type} [DecidableEq α] {I : List α} {A : Matrix α α} {t d : Rat}

def line (A : Matrix α α) (t : Rat) : Matrix α α := fun i j => δ i j + t*A i j

theorem form_id (d : I.Nodup) (x : α → Rat) : form I δ x = dot I x x := by
  refine dot_congr ?_ (fun _ _ => rfl)
  intro i hi
  exact total_δ d hi x

theorem form_path (n : I.Nodup) (A : Matrix α α) (t : Rat) (x : α → Rat) :
    form I (line A t) x = dot I x x + t*form I A x := by
  have h := form_line I δ A 1 t x
  simp only [Rat.one_mul,form_id n] at h; exact h

@[simp] theorem line_zero (A : Matrix α α) : line A 0 = δ := by
  funext i j; unfold line; grind

@[simp] theorem line_one (A : Matrix α α) : line A 1 = addId A := by
  funext i j; unfold line addId addM; grind

theorem Symmetric.line (s : Symmetric A) (t : Rat) : Symmetric (FJ.MaxDet.line A t) := by
  intro i j
  rw [FJ.MaxDet.line,FJ.MaxDet.line,s i j,δ_symm i j]

theorem path_pd (s : Symmetric A) (n : I.Nodup) (p : PD (addId A) I)
    (l : 0 ≤ t) (u : t ≤ 1) : PD (line A t) I := by
  refine PositiveOn.pd ?_ (s.line _) n
  intro x v
  have f : 0 < dot I x x := by
    have := dot_nonneg I x
    have : dot I x x ≠ 0 := fun t => by obtain ⟨i,hi,z⟩ := v; exact z (dot_zero t i hi)
    grind
  have a : 0 < form I (line A 1) x :=
    (show PD (line A 1) I by rw [line_one]; exact p).forms (s.line 1) x v
  rw [form_path n] at a ⊢
  rcases (Rat.le_total : 0 ≤ form I A x ∨ form I A x ≤ 0) with h|h
  · have := Rat.mul_nonneg l h; grind
  have := Rat.mul_nonneg (show 0 ≤ 1-t by grind) (show 0 ≤ -form I A x by grind)
  grind

theorem path_trace (I : List α) (A : Matrix α α) (t : Rat) :
    tr I (line A t) = I.length+t*tr I A := by
  simp only [tr,line,δ_self,total_add,total_const,mul_total]; grind

theorem path_bound (n : I.Nodup) (A : Matrix α α) (d : Rat) (p : 0 < t) :
    CompressionBound I I (line A t) (line A (t+d)) δ (1+d/t) (d/t) := by
  intro x
  have f (i : α) (hi : i ∈ I) : dot I (δ i) x = x i := total_δ n hi x
  rw [form_path n,form_path n,total_congr (g := fun j => x j*x j)
    (fun j hj => by rw [f j hj]),← dot]
  rw [show (1+d/t)*(dot I x x+t*form I A x) =
    dot I x x+(t+d)*form I A x+d/t*dot I x x by grind]
  exact Rat.le_refl

end FJ.MaxDet
