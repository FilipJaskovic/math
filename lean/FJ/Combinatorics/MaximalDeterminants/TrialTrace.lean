import FJ.Combinatorics.MaximalDeterminants.DetPath

/-! Evaluation of a linear trial for the logarithmic derivative. -/

namespace FJ.MaxDet

variable {α : Type} {I : List α} {A : Matrix α α} {t d : Rat}

theorem form_combo (s : Symmetric A) (I : List α) (x y : α → Rat) (c : Rat) :
    form I A (fun j => x j+c*y j) =
      form I A x + 2*c*dot I (mv I A x) y + c*c*form I A y := by
  have t := mv_adjoint I I A y x
  rw [s.transposed] at t
  have l : mv I A (fun j => x j + c*y j) = fun j => 1*mv I A x j+c*mv I A y j := by
    funext j
    rw [mv,dot_comm]
    have v := dot_linear I x y (A j) 1 c
    simp only [Rat.one_mul] at v
    rw [v,dot_comm I x,dot_comm I y]; unfold mv; grind
  unfold form
  rw [l,dot_linear,dot_comm I (mv I A x),dot_comm I (mv I A y)]
  have r (z : α → Rat) : dot I (fun i => x i+c*y i) z = dot I z x+c*dot I z y := by
    have e := dot_linear I x y z 1 c
    simp only [Rat.one_mul] at e
    rw [e,dot_comm I x,dot_comm I y]
  rw [r,r,t]; grind

variable [DecidableEq α]

theorem path_trial_row (s : Symmetric A) (n : I.Nodup) {i : α} (hi : i ∈ I) (t r : Rat) :
    2*dot I (δ i) (line A r i) - form I (line A t) (line A r i) =
      1-t*A i i-(r*r+2*r*t)*dot I (A i) (A i)-t*r*r*form I A (A i) := by
  have f : ∀ j ∈ I, mv I A (δ i) j = A i j := fun j _ => by
    rw [mv,dot_comm,dot,total_δ n hi,s i j]
  have z : ∀ j ∈ I, mv I δ (δ i) j = δ i j := fun j hj => total_δ n hj _
  have x : dot I (δ i) (line A r i) = 1+r*A i i := by
    rw [dot,total_δ n hi,line,δ_self]
  rw [x,form_path n,← form_id n,show line A r i = fun j => δ i j+r*A i j from rfl,
    form_combo δ_symm,form_combo s,form_unit n hi,form_unit n hi,form_id n,δ_self,
    dot_congr z (fun _ _ => rfl),dot_congr f (fun _ _ => rfl),
    show dot I (δ i) (A i) = A i i from total_δ n hi _]
  grind

theorem path_trial (s : Symmetric A) (n : I.Nodup) (t r : Rat) :
    trial I I (line A t) δ (line A r) =
      I.length-t*tr I A-(r*r+2*r*t)*energy I I A-t*r*r*trCube I A := by
  rw [trial,total_congr (fun _ hi => path_trial_row s n hi t r),
    total_sub,total_sub,total_sub,total_const,mul_total,mul_total,mul_total,cube_lines s,
    energy,tr]
  simp only [gram_at,tr]; grind

end FJ.MaxDet
