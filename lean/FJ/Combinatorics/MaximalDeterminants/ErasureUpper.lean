import FJ.Combinatorics.MaximalDeterminants.Retention

/-! A matching upper estimate, in terms of any squared norm bound. -/

namespace FJ.MaxDet

variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {I : List α} {J : List β} {T : Matrix α β}

theorem mix_upper {n k : Nat} (h : k ≤ n) {x y C : Rat} (b : 0 ≤ C)
    (u : x ≤ C*n) (v : y ≤ C*n) :
    (n : Rat) * (prob 4 n k*x + (prob 2 n k-prob 4 n k)*y) ≤
    C * (((n-k : Nat) : Rat)*((n-k : Nat) : Rat)) := by
  have p := prob_nonneg 4 n k h
  have q : 0 ≤ prob 2 n k-prob 4 n k := by
    have := prob_mono (show 2 ≤ 4 by decide) h
    grind
  have t := Rat.mul_le_mul_of_nonneg_left u p
  have s := Rat.mul_le_mul_of_nonneg_left v q
  have f : prob 4 n k*x + (prob 2 n k-prob 4 n k)*y ≤ prob 2 n k*(C*n) := by grind
  refine Rat.le_trans (Rat.mul_le_mul_of_nonneg_left f Rat.natCast_nonneg) ?_
  rw [show (n : Rat)*(prob 2 n k*(C*n)) = C*(prob 2 n k*((n : Rat)*n)) by grind]
  exact Rat.mul_le_mul_of_nonneg_left (prob_two h) b

/-- B is the integer part of the permitted cost. A sufficient condition on C
is C ≥ max(r−1, ‖T‖²−s). We use just the fourth moment of the singular values. -/
theorem erasure_upper (d : I.Nodup) (e : J.Nodup) (g : Signs T I J) (B : Nat)
    {C : Rat} (b : 0 ≤ C) (ur : I.length - (1 : Rat) ≤ C)
    (ut : energy I I (gram J T) ≤ (C+J.length) * (I.length * (J.length : Rat))) :
    let u : Rat := ((I.length * J.length - B : Nat) : Rat)
    ∃ (X : Matrix α β) (D : α → Rat),
      (∀ i ∈ I, ∀ j ∈ J, Integral (X i j)) ∧ (∀ i ∈ I, D i ≤ J.length) ∧
      energy I J (subM X T) ≤ B ∧
      (I.length : Rat)*J.length * gramError I J X D ≤ C * (u*u) := by
  intro u
  let L := pairs I J
  let k := min B L.length
  have h : k ≤ L.length := Nat.min_le_right _ _
  have n : (L.length : Rat) = (I.length : Rat)*J.length := by
    unfold L; rw [length_pairs,Rat.natCast_mul]
  have nk : ((L.length-k : Nat) : Rat) = u := by
    unfold u k L; rw [length_pairs]; congr 1; omega
  obtain ⟨K,s,z,l,t⟩ := sample_choice k (pairs_nodup d e) h (fun K => off I J (mask K T))
  obtain ⟨a,c⟩ := mask_bounds g K
  refine ⟨mask K T,fun i => gram J (mask K T) i i,a,c,?_,?_⟩
  · have w := mask_cost d e g z s
    have r : K.length+k = L.length := by rw [l]; exact Nat.sub_add_cancel h
    have v := Rat.natCast_le_natCast.mpr (show k ≤ B from Nat.min_le_left _ _)
    have m := congrArg (fun x : Nat => (x : Rat)) r
    simp only [Rat.natCast_add,n] at m
    grind
  · rw [← off_eq,← n,← nk]
    refine Rat.le_trans (Rat.mul_le_mul_of_nonneg_left t Rat.natCast_nonneg) ?_
    rw [sample_off d e h g]
    apply mix_upper h b
    · rw [off_sign d g] at ut
      rw [n]; grind
    · rw [n,show (I.length : Rat) * (I.length-1) * J.length =
          (I.length-1 : Rat)*(I.length*(J.length : Rat)) by grind]
      exact Rat.mul_le_mul_of_nonneg_right ur (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg)

theorem orthogonal_columns_error (d : I.Nodup) (e : J.Nodup) (g : Signs T I J)
    (hc : ∀ i ∈ J, ∀ j ∈ J, gram I (transpose T) i j = δ i j * I.length) :
    gramError I J T (fun i => gram J T i i) =
    (I.length : Rat)*J.length*(I.length - (J.length : Rat)) := by
  have a : energy J J (gram I (transpose T)) = J.length * ((I.length : Rat)*I.length) := by
    rw [energy_sum,← total_const]
    apply total_congr
    intro i hi
    rw [← total_δ e hi (fun _ => (I.length : Rat)*I.length)]
    apply total_congr
    intro j hj
    rw [hc i hi j hj]; by_cases ne : i = j
    · subst j; simp
    · simp [δ_zero ne]
  rw [← energy_gram,off_sign d g] at a
  rw [← off_eq]; grind

end FJ.MaxDet
