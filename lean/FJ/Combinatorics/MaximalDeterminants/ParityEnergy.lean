import FJ.Combinatorics.MaximalDeterminants.BandCases

/-! Congruences for squared Gram errors. -/

namespace FJ.MaxDet

variable {α β : Type} {I : List α} {J : List β} {A : Matrix α α} {x y : Rat}

theorem Integral.unit_gap (h : Integral x) (t : x ≠ 0) : 1 ≤ x*x := by
  obtain ⟨z,rfl⟩ := h
  have n : z ≠ 0 := by intro e; subst z; simp at t
  have p : 0 < z*z := by
    by_cases v : 0 < z
    · exact Int.mul_pos v v
    have := Int.mul_pos (show 0 < -z by omega) (show 0 < -z by omega)
    grind
  have z' := Rat.intCast_le_intCast.mpr (show 1 ≤ z*z by omega)
  rwa [Rat.intCast_mul,Rat.intCast_one] at z'

theorem Integral.twice_square (h : Integral x) : ModFour (x*x+x*x) (x+x) := by
  obtain ⟨z,rfl⟩ := h
  rcases (show ∃ k : Int, z = 2*k ∨ z = 2*k+1 from ⟨z/2,by omega⟩) with ⟨k,q|q⟩
  · subst z
    exact ⟨2*k*k-k,by simp only [Rat.intCast_sub,Rat.intCast_mul,Rat.intCast_ofNat]; grind⟩
  subst z
  exact ⟨2*k*k+k,by simp only [Rat.intCast_add,Rat.intCast_mul,Rat.intCast_ofNat]; grind⟩

theorem Integral.sum_square
    (g : ∀ i ∈ I, ∀ j ∈ I, Integral (A i j)) (s : Symmetric A)
    (z : ∀ i ∈ I, A i i = 0) : ModFour (energy I I A) (total I fun i => total I (A i)) := by
  induction I with
  | nil => exact .refl _
  | cons i I ih =>
    have e := ih
      (fun _ hj _ hk => g _ (List.mem_cons_of_mem _ hj) _ (List.mem_cons_of_mem _ hk))
      (fun _ hj => z _ (List.mem_cons_of_mem _ hj))
    have f := ModFour.total_congr (I := I) (x := fun j => A i j*A i j + A i j*A i j)
      (y := fun j => A i j + A i j) (fun j hj => (g i (by simp) j (by simp [hj])).twice_square)
    rw [total_add,total_add I (A i) (A i)] at f
    have q := f.add e
    rw [energy_cons,s.transposed,z i (by simp),total_cons,total_cons,z i (by simp)]
    simp only [total_cons,total_add]
    rw [total_congr (f := fun j => A j i) (g := A i) (fun j _ => s j i)]
    unfold dot
    simp only [Rat.zero_mul,Rat.zero_add,←Rat.add_assoc]; exact q

theorem half_square_congr (h : ModFour x y) (p : Integral (y/2)) :
    ModFour (x*x/4) (y*y/4) := by
  obtain ⟨z,e⟩ := h
  obtain ⟨k,t⟩ := p
  refine ⟨(k+z)*z,?_⟩
  rw [Rat.intCast_mul,Rat.intCast_add,e]
  have v : y = 2*(k : Rat) := by grind
  rw [v]; grind

theorem sign_half_integral {f : α → Rat} (h : ∀ i ∈ I, Sign (f i)) (e : I.length%2 = 0) :
    Integral (total I f/2) := by
  let g := fun i => (f i - 1)/2
  have p : Integral (total I g) := integral_sum fun i hi => by
    rcases h i hi with a|a
    · exact ⟨0,by unfold g; rw [a]; simp; grind⟩
    exact ⟨-1,by unfold g; rw [a]; simp; grind⟩
  have q : (I.length : Rat) = 2*((I.length/2 : Nat) : Rat) := by
    rw [show (2 : Rat) = ((2 : Nat) : Rat) from rfl,← Rat.natCast_mul]
    exact Rat.natCast_inj.mpr (by omega)
  have f₁ : total I f/2 = total I g + ((I.length/2 : Nat) : Rat) := by
    unfold g
    simp only [Rat.div_def,total_mul,total_sub,total_const]
    grind
  rw [f₁]
  exact p.add ⟨_,(Rat.intCast_natCast _).symm⟩

end FJ.MaxDet
