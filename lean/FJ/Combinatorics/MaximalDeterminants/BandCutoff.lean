import FJ.Combinatorics.MaximalDeterminants.BandTriangleFree

/-! The two hypotheses give the same sharp energy in the constant-product case. -/

namespace FJ.MaxDet.Band

variable {α β : Type} [DecidableEq α] {I : List α} {J : List β} {H : Matrix α β}
  {n E t : Rat}

theorem cutoff_scaled (_p : 0 < n) :
    cutoff n*(n*n*n) = 8*n*(n+4) := by
  unfold cutoff; grind

theorem Shape.strict_cubic (g : Shape I J H n)
    (l : LogLE (det (normalizedGram J H) I)⁻¹ (cutoff n))
    (z : 0 < energy I I (quarter J H n)) :
    let A := quarter J H n
    8*n*energy I I A-64*trCube I A/3 < 8*n*(n+4) := by
  let G := normalizedGram J H
  let X := subM G δ
  have p := normalized_pd g.width_pos (Rat.ne_of_gt (Rat.inv_pos.mp l.pos))
  have s := normalized_symm J H
  have q : 0 < pivotLoss I G := by
    have e := p.loss_nonneg s
    have u := p.error_loss s g.rows g.correlation (show 0 < (1 : Rat) by decide)
    by_cases w : pivotLoss I G = 0
    · change energy I I (normalizedError J H) ≤ potential 1 (pivotLoss I G) at u
      rw [w,show potential 1 0 = 0 by unfold potential; grind] at u
      have v := Rat.mul_le_mul_of_nonneg_right u (sq_nonneg n)
      rw [g.scale_energy,quarter_energy] at v
      grind
    unfold G at *; grind
  have h : PD (addId X) I := by unfold X; rw [subId_addId]; exact p
  have t : 0 < pivotLoss I (addId X) := by unfold X; rw [subId_addId]; exact q
  obtain ⟨b,v,f⟩ := cubic_det_strict s.subId g.rows h t (by rw [g.equal]; exact g.width_pos)
  rw [subId_addId] at f
  have y := f.compare l
  rw [cubicTrace,trace_subId g.correlation] at v
  have a : energy I I (normalizedError J H)/2-trCube I (normalizedError J H)/3 < cutoff n := by
    unfold normalizedError; grind
  have np := g.pos
  have u := Rat.mul_lt_mul_of_pos_right a (Rat.mul_pos (Rat.mul_pos np np) np)
  have e : normalizedError J H = fun i j => (4*n⁻¹)*quarter J H n i j := by
    rw [g.scaled]; funext i j; unfold quarter; grind
  rw [cutoff_scaled np,e,energy_scaled,cube_scaled] at u
  rw [show ((4*n⁻¹*(4*n⁻¹))*energy I I (quarter J H n)/2 -
      (4*n⁻¹*(4*n⁻¹)*(4*n⁻¹)*trCube I (quarter J H n))/3)*(n*n*n) =
      8*n*energy I I (quarter J H n)-64*trCube I (quarter J H n)/3 by grind] at u
  exact u

theorem near_energy (p : 1024 ≤ n) (e : n ≤ E) (u : 16*E ≤ 18*n)
    (f : n*E+4*t ≤ E*E) (g : 8*n*E-64*t/3 < 8*n*(n+4)) :
    E ≤ 33*n/32 := by
  have a := Rat.mul_nonneg (show 0 ≤ 9*n/8-E by grind) (show 0 ≤ E-n by grind)
  have b : n*E < n*(n+16) := by grind
  have c := Rat.lt_of_mul_lt_mul_left b (by grind)
  grind

theorem gap_four (f : ModFour E 0) (g : ModFour n 0) (e : n ≤ E) (l : E < n+4) : E = n := by
  obtain ⟨z,rfl⟩ := f
  obtain ⟨w,rfl⟩ := g
  have p : w ≤ z := Rat.intCast_le_intCast.mp (by grind)
  have q : z < w+1 := Rat.intCast_lt_intCast.mp (by rw [Rat.intCast_add,Rat.intCast_one]; grind)
  rw [show z = w by omega]

variable [DecidableEq β]

theorem Both.sharp_energy (g : Both I J H n) (h : High I J H n)
    (z : 0 < energy I I (quarter J H n)) : energy I I (quarter J H n) = n := by
  have p := g.sharp_lower z
  have v := g.large
  have u := g.q_bound h
  rw [quarter_energy] at u
  apply gap_four (g.lattice g.rowU g.colU) g.mult_four p
  rcases h with l|t
  · have f := g.strict_cubic l z
    have t := near_energy v p u g.estimate f
    dsimp only at f
    rw [g.cube_zero (narrow v t) z] at f
    exact Rat.lt_of_mul_lt_mul_left (show 8*n*energy I I (quarter J H n) < 8*n*(n+4) by grind) (show 0 ≤ 8*n by grind)
  rw [quarter_energy] at t
  grind

end FJ.MaxDet.Band
