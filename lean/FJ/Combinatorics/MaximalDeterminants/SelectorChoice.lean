import FJ.Combinatorics.MaximalDeterminants.SelectorMoments

/-! Simultaneous approximation of a finite collection of weighted sums. -/

namespace FJ.MaxDet.Coin

variable {α β : Type} [DecidableEq α] (c : Coin) {G : List α} {m : Nat} {t : Rat}

theorem scaled_moment (d : G.Nodup) (z : α → Rat) (s : 0 < t)
    (a : 4*(m : Rat)*dot G z z ≤ t*t) :
    (c.selectors G).avg (fun x => c.centered G z x^(2*m)*((t*t)^m)⁻¹) ≤ (1/2 : Rat)^m := by
  rw [Draw.times]
  have p := Rat.mul_pos s s
  have v := c.even_moment d z m
  have f : 0 ≤ 2*(m : Rat)*dot G z z :=
    Rat.mul_nonneg (by have : 0 ≤ (m : Rat) := Rat.natCast_nonneg; grind) (dot_nonneg _ _)
  have e := Rat.le_trans v (pow_base f (show 2*(m : Rat)*dot G z z ≤ 1/2*(t*t) by grind) m)
  have g := Rat.mul_le_mul_of_nonneg_right e
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.pow_pos (n := m) p)))
  rw [power_product (1/2) (t*t) m,Rat.mul_assoc,Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.pow_pos p)),Rat.mul_one] at g
  exact g

theorem choose (d : G.Nodup) (B : List β) (z : β → α → Rat) (w : α → Rat)
    (p : 0 < c.p) (s : 0 < t) (v : 0 < m)
    (a : ∀ i ∈ B, 4*(m : Rat)*dot G (z i) (z i) ≤ t*t)
    (b : (B.length : Rat)*(1/2 : Rat)^m ≤ 1/2)
    (h : ∀ g ∈ G, 0 ≤ w g) (f : 0 < total G w) :
    ∃ x : α → Bool, total G (fun i => bit x i*w i) ≤ 4*c.p*total G w ∧
      ∀ i ∈ B, AbsLe (c.centered G (z i) x) t := by
  let P := c.selectors G
  let err (x : α → Bool) (i : β) := c.centered G (z i) x^(2*m)*((t*t)^m)⁻¹
  let W := 4*c.p*total G w
  have wp : 0 < W := Rat.mul_pos (by grind) f
  let cost (x : α → Bool) := total G (fun i => bit x i*w i) * W⁻¹
  have e (x : α → Bool) (_ : P.possible x) (i : β) (_ : i ∈ B) : 0 ≤ err x i :=
    Rat.mul_nonneg (even_nonneg _ _) (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.pow_pos (Rat.mul_pos s s))))
  have y (x : α → Bool) (_ : P.possible x) : 0 ≤ cost x :=
    Rat.mul_nonneg (total_nonneg fun i hi => Rat.mul_nonneg (by unfold bit; split <;> decide) (h i hi))
      (Rat.le_of_lt (Rat.inv_pos.mpr wp))
  have q : P.avg cost = 1/4 := by
    unfold cost P
    rw [Draw.times,c.weight,show c.p*total G w = W/4 by unfold W; grind]
    grind
  obtain ⟨x,_,u,g⟩ := P.select (b := (1/2 : Rat)^m) B err cost e y (fun i hi => c.scaled_moment d _ s (a i hi)) (by rw [q]; grind)
  refine ⟨x,?_,?_⟩
  · have := Rat.mul_lt_mul_of_pos_right u wp
    unfold cost at this
    rw [Rat.mul_assoc,Rat.inv_mul_cancel _ (Rat.ne_of_gt wp),Rat.mul_one,Rat.one_mul] at this
    exact Rat.le_of_lt this
  intro i hi
  have r := Rat.pow_pos (n := m) (Rat.mul_pos s s)
  have q := Rat.mul_lt_mul_of_pos_right (g i hi) r
  unfold err at q
  rw [Rat.mul_assoc,Rat.inv_mul_cancel _ (Rat.ne_of_gt r),Rat.mul_one,Rat.one_mul,even_power] at q
  exact abs_square (Rat.le_of_lt s) (pow_reflect (sq_nonneg t) v (Rat.le_of_lt q))

end FJ.MaxDet.Coin
