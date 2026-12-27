import FJ.Combinatorics.MaximalDeterminants.TailBound

/-! Squared norm after subtracting a linear combination of other rows. -/

namespace FJ.MaxDet.Band

variable {α β : Type} {I K T : List α} {J : List β} {H : Matrix α β}
  {n : Rat} {i : α}

theorem projected_cost (T : List α) (J : List β) (H : Matrix α β) (x : α → Rat)
    (i : α) (b : Rat) :
    let y := fun j => H i j - b*mv T (transpose H) x j
    dot J y y = gram J H i i - 2*b*dot T (gram J H i) x + b*b*gain T J H x := by
  let f := mv T (transpose H) x
  have t : dot J (H i) f = dot T (gram J H i) x := by
    rw [dot_comm,mv_adjoint J T (transpose H) x (H i)]
    exact dot_congr (fun k _ => gram_symm J H k i) (fun _ _ => rfl)
  let y := fun j => H i j - b*f j
  have e (j : β) : y j*y j = H i j*H i j - 2*b*(H i j*f j) + b*b*(f j*f j) := by
    unfold y; grind
  change dot J y y = _
  rw [dot,total_congr (fun j _ => e j),total_add,total_sub,mul_total,mul_total]
  unfold dot at t; rw [t]
  rfl

variable [DecidableEq α]

theorem Shape.shift_cost (g : Shape I J H n) (d : T.Nodup)
    (hi : i ∈ I) (v : i ∉ T) (X : Matrix α α) :
    let U := shiftRows T H (fun x y => n⁻¹ * X x y)
    normalizedGram J U i i = 1 - n⁻¹*n⁻¹*(2*dot T (gram J H i) (X i)-dot T (X i) (X i))
      + n⁻¹*n⁻¹*n⁻¹*form T (dev J H n) (X i) := by
  have y : shiftRows T H (fun x y => n⁻¹ * X x y) i =
      fun j => H i j - n⁻¹ * mv T (transpose H) (X i) j := by
    funext j
    rw [shiftRows,if_neg v,mm,mv,dot,← mul_total]
    apply congrArg (H i j - ·)
    exact total_congr fun _ _ => by unfold transpose; grind
  have c := g.pos
  dsimp only
  rw [normalizedGram,g.size,gram_at,y,projected_cost,g.signs.diag hi,g.size,dev,
    form_sub,form_gram,form_diag d,mul_total]
  unfold dot; grind

def halfSign (v : Rat) : Rat := if v < 0 then -2 else 2

theorem halfSign_sq (v : Rat) : halfSign v * halfSign v = 4 := by unfold halfSign; split <;> grind

theorem halfSign_bound {v : Rat} (h : ModFour v 2) : 4 ≤ v*halfSign v := by
  obtain ⟨s,o,t⟩ := opposite_sign h
  unfold halfSign; rcases o with rfl|rfl <;> split <;> grind

omit [DecidableEq α] in
theorem signed_form {A : Matrix α α} (e : ∀ i ∈ T, ∀ k ∈ T, Integral (A i k/4)) (x : α → Rat) :
    form T A (fun i => halfSign (x i)) ≤ energy T T A := by
  unfold form mv dot
  simp only [← total_mul,energy_sum]
  apply total_mono
  intro i hi
  apply total_mono
  intro k hk
  have v := int_abs (e i hi k hk)
  unfold AbsLe at v; unfold halfSign
  split <;> split <;> grind

def signedRow (J : List β) (H : Matrix α β) (i k : α) := halfSign (gram J H i k)

theorem Split.shear_bound (t : Split I J H K T) (g : Shape I J H n) (hi : i ∈ K) :
    let U := shiftRows T H (fun x y => n⁻¹ * signedRow J H x y)
    normalizedGram J U i i ≤ 1 - 4*n⁻¹*n⁻¹*T.length +
      n⁻¹*n⁻¹*n⁻¹*FJ.MaxDet.energy T T (dev J H n) := by
  have c := g.pos
  have p := Rat.inv_pos.mpr c
  have f : (T.length : Rat)*4 ≤ dot T (gram J H i) (signedRow J H i) := by
    rw [← total_const]
    exact total_mono fun j hj =>
      halfSign_bound (g.cross (t.left hi) (t.right hj) (t.different _ hi _ hj))
  have s : dot T (signedRow J H i) (signedRow J H i) = T.length * (4 : Rat) := by
    rw [← total_const]; exact total_congr fun _ _ => halfSign_sq _
  have v := Rat.mul_le_mul_of_nonneg_left f (sq_nonneg n⁻¹)
  have w := Rat.mul_le_mul_of_nonneg_left
    (signed_form (T := T) (A := dev J H n) (fun _ hj _ hk =>
      g.aligned (t.right hj) (t.right hk) (t.second _ hj _ hk)) (gram J H i))
    (Rat.mul_nonneg (sq_nonneg n⁻¹) (Rat.le_of_lt p))
  dsimp only
  rw [g.shift_cost (t.nodup g).2.1 (t.left hi) ((t.nodup g).2.2 i hi) (signedRow J H),s]
  unfold signedRow at *
  grind

end FJ.MaxDet.Band
