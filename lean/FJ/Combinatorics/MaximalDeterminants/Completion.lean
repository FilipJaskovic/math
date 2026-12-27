import FJ.Combinatorics.MaximalDeterminants.SmallProjection

/-! Completing a rectangular Hadamard matrix of deficiency one or two. -/

namespace FJ.MaxDet

variable {α β : Type} [DecidableEq α] [DecidableEq β] {I : List α} {J : List β}
  {U : Matrix α β} {i : α} {j : β} {x y : β → Rat}

theorem Orthogonal.perp_row (u : Orthogonal I J U J.length) (d : I.Nodup) (e : J.Nodup)
    (hi : i ∈ I) (hj : j ∈ J) : dot J (U i) (remainderGram I U J.length j) = 0 := by
  let G := gram I (transpose U)
  have f : mm J U G i j = J.length * U i j := by
    change mm J U (mm I (transpose U) U) i j = _
    rw [← mm_assoc,mm]
    change total I (fun k => gram J U i k*U k j) = _
    rw [total_congr (g := fun k => J.length*(δ i k*U k j))
      (fun k hk => by rw [u i hi k hk,Rat.mul_assoc]),mul_total,total_δ d hi (fun k => U k j)]
  have g : dot J (G j) (U i) = mm J U G i j :=
    total_congr fun k _ => by change G j k * U i k = U i k * G k j
                              rw [Rat.mul_comm,show G j k = G k j from gram_symm I (transpose U) j k]
  rw [dot_comm,show remainderGram I U J.length j =
    (fun k => J.length*δ j k-G j k) from rfl,dot_sub,g,f,dot_smul,dot,total_δ e hj (U i)]
  grind

omit [DecidableEq α] in
theorem Signs.even_remainder (s : Signs U I J) (p : J.length%2 = 0) (q : I.length%2 = 0)
    {k : β} (hj : j ∈ J) (hk : k ∈ J) : Integral (remainderGram I U J.length j k / 2) := by
  have v := sign_half_integral (I := I) (f := fun i => U i j * U i k)
    (fun i hi => (s i hi j hj).mul (s i hi k hk)) q
  have r : Integral ((J.length : Rat)/2) := by
    refine ⟨(J.length/2 : Nat),?_⟩
    rw [Rat.intCast_natCast]
    have w : (J.length : Rat) = 2*((J.length/2 : Nat) : Rat) := by
      rw [show (2 : Rat) = ((2 : Nat) : Rat) from rfl,← Rat.natCast_mul]
      exact Rat.natCast_inj.mpr (by omega)
    rw [w]; grind
  have u := (r.mul (delta_int j k)).sub v
  refine Eq.mpr (congrArg Integral ?_) u
  unfold remainderGram subM FJ.MaxDet.diag gram mm transpose
  grind

theorem Hadamard.complete_one (g : Hadamard I J U) (d : I.Nodup) (e : J.Nodup)
    (l : I.length+1 = J.length) : ∃ x, Perpendicular I J U x := by
  have p := Rat.natCast_pos.mpr (show 0 < J.length by omega)
  have q : (J.length : Rat)-I.length = ((1 : Nat) : Rat) := by rw [← l,Rat.natCast_add]; grind
  have z := g.2.remainder g.1 d e p rfl q
  have w (j : β) (hj : j ∈ J) : remainderGram I U J.length j j = 1 := g.1.remainder_diag q hj
  obtain ⟨i,hi,t⟩ := z.pivot_exists
  refine ⟨_,?_,fun _ hk => g.2.perp_row d e hk hi⟩
  intro j hj
  have f := z.line hi t hj hj
  rw [w j hj,w i hi] at f
  apply Sign.of_sq
  grind

theorem Hadamard.complete_two (g : Hadamard I J U) (d : I.Nodup) (e : J.Nodup)
    (l : I.length+2 = J.length) (p : J.length%2 = 0) :
    ∃ x y, Perpendicular I J U x ∧ Perpendicular I J U y ∧ dot J x y = 0 := by
  let G := remainderGram I U J.length
  have v := Rat.natCast_pos.mpr (show 0 < J.length by omega)
  have q : (J.length : Rat)-I.length = ((2 : Nat) : Rat) := by rw [← l,Rat.natCast_add]; grind
  have z := g.2.remainder g.1 d e v rfl q
  have w (j : β) (hj : j ∈ J) : G j j = 2 := g.1.remainder_diag q hj
  have b (j : β) (hj : j ∈ J) (k : β) (hk : k ∈ J) : Integral (G j k/2) :=
    g.1.even_remainder p (by omega) hj hk
  obtain ⟨i,hi,_⟩ := z.pivot_exists
  obtain ⟨j,hj,t⟩ := z.second_axis w b rfl hi
  refine ⟨_,_,⟨fun _ hk => (z.sign_pair w b hi hj t hk).1,?_⟩,
    ⟨fun _ hk => (z.sign_pair w b hi hj t hk).2,?_⟩,z.axis_orthogonal w hi hj⟩
  · intro l hl
    have r : dot J (U l) (G i) = 0 := g.2.perp_row d e hl hi
    have s : dot J (U l) (G j) = 0 := g.2.perp_row d e hl hj
    change dot J (U l) (fun k => (G i k+G j k)/2) = 0
    rw [← show (dot J (U l) (G i)+dot J (U l) (G j))/2 = 0 by rw [r,s]; grind]
    simp only [dot,← total_add,Rat.div_def,← total_mul]
    exact total_congr fun _ _ => by grind
  intro l hl
  have r : dot J (U l) (G i) = 0 := g.2.perp_row d e hl hi
  have s : dot J (U l) (G j) = 0 := g.2.perp_row d e hl hj
  change dot J (U l) (fun k => (G i k-G j k)/2) = 0
  rw [← show (dot J (U l) (G i)-dot J (U l) (G j))/2 = 0 by rw [r,s]; grind]
  simp only [dot,← total_sub,Rat.div_def,← total_mul]
  exact total_congr fun _ _ => by grind

end FJ.MaxDet
