import FJ.Combinatorics.MaximalDeterminants.CornerGram

/-! The leading term of the squared Gram error of a square corner.
We work before division of the sign matrix by the square root of the retained order. -/

namespace FJ.MaxDet

variable {α β : Type} [DecidableEq α] [DecidableEq β]
  {I K : List α} {L J : List β} {A : Matrix α β} {s : Rat}

theorem square_error (h : RankOneGram I J A (I.length-1))
    (q : RankOneGram J I (transpose A) (I.length-1))
    (m : ∀ j ∈ J, colSum I A j = s) (p : s*s = 2*I.length-1)
    (g : Signs A I J) (d : I.Nodup) (e : J.Nodup) (dk : K.Nodup) (dl : L.Nodup)
    (rk : K ⊆ I) (cl : L ⊆ J) (len : L.length = K.length) :
    let D : Rat := K.length
    let x := fun i => total L (A i)
    energy I I (cornerError J A K L I.length) - (3*D*D+1)*(I.length-D) =
      4*D*D-2*D-4*s*cornerSum K L A + 2*dot K x x - energy K K (stripError A L) := by
  let x := fun i => total L (A i)
  have f : dot K (fun i => s-x i) (fun i => s-x i) =
      K.length*(s*s)-2*s*cornerSum K L A+dot K x x := by
    unfold dot
    rw [total_congr (g := fun i => s*s - 2*s*x i + x i*x i)
      (fun i _ => by grind),total_add,total_sub,total_const,mul_total]
    rfl
  have t := corner_gram h q m p g d e dk dl rk cl
  dsimp only at t ⊢
  rw [t,f,p,len]
  grind

omit [DecidableEq β] in
theorem strip_control (g : Signs A K L) :
    energy K K (stripError A L) ≤
      K.length*(K.length*((1+(L.length : Rat))*(1+L.length))) := by
  refine AbsLe.energy ?_
  intro i hi j hj
  by_cases z : i = j
  · subst j
    rw [strip_hollow g (List.Subset.refl L) hi]
    have := Rat.natCast_nonneg (a := L.length)
    exact .zero (by grind)
  have e := AbsLe.mm (fun k hk => (g i hi k hk).absLe)
    (B := transpose A) (j := j) (fun k hk => (g j hj k hk).absLe)
  rw [stripError,δ_zero z,Rat.mul_zero,Rat.add_zero]
  simp only [Rat.mul_one] at e
  exact (AbsLe.self (by decide : (0 : Rat) ≤ 1)).sub e

omit [DecidableEq α] [DecidableEq β] in
theorem strip_sums (g : Signs A K L) :
    AbsLe (cornerSum K L A) (area K L) ∧
    dot K (fun i => total L (A i)) (fun i => total L (A i)) ≤
      K.length*((L.length : Rat)*L.length) := by
  have v (i : α) (hi : i ∈ K) : AbsLe (total L (A i)) L.length := by
    have e := AbsLe.total fun j hj => (g i hi j hj).absLe
    rwa [total_const,Rat.mul_one] at e
  refine ⟨?_,?_⟩
  · have u := AbsLe.total v
    rwa [total_const] at u
  rw [← total_const]
  exact total_mono fun i hi => (v i hi).square

theorem square_bound (h : RankOneGram I J A (I.length-1))
    (q : RankOneGram J I (transpose A) (I.length-1))
    (m : ∀ j ∈ J, colSum I A j = s) (p : s*s = 2*I.length-1) (t : 0 ≤ s)
    (g : Signs A I J) (d : I.Nodup) (e : J.Nodup) (dk : K.Nodup) (dl : L.Nodup)
    (rk : K ⊆ I) (cl : L ⊆ J) (len : L.length = K.length) (b : 1 ≤ K.length) :
    let D : Rat := K.length
    AbsLe (energy I I (cornerError J A K L I.length) - (3*D*D+1)*(I.length-D))
      (D*D*(4*s+4+2*D+(1+D)*(1+D))) := by
  have f : Signs A K L := fun i hi j hj => g i (rk hi) j (cl hj)
  have a := strip_control f
  obtain ⟨y,z⟩ := strip_sums f
  have r := (AbsLe.self t).mul y
  have u := dot_nonneg K (fun i => total L (A i))
  have w := energy_nonneg K K (stripError A L)
  have t₁ : 1 ≤ (K.length : Rat) := by simpa using Rat.natCast_le_natCast.mpr b
  have t₂ := Rat.mul_le_mul_of_nonneg_right t₁ (show 0 ≤ (K.length : Rat) by grind)
  dsimp only
  rw [square_error h q m p g d e dk dl rk cl len]
  unfold area at r
  rw [len] at a r z
  unfold AbsLe at *
  grind

end FJ.MaxDet
