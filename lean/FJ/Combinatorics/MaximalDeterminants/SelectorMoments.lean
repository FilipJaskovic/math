import FJ.Combinatorics.MaximalDeterminants.Selectors

/-! Even moments of a centered weighted Bernoulli sum, by resampling. -/

namespace FJ.MaxDet.Coin

variable {α : Type} (c : Coin) {G : List α} {i : α}

def centered (G : List α) (z : α → Rat) (x : α → Bool) :=
  total G fun i => (bit x i - c.p)*z i

variable [DecidableEq α]

theorem change (d : G.Nodup) (h : i ∈ G) (z : α → Rat) (x : α → Bool) :
    c.centered G z (mark i true x)-c.centered G z (mark i false x) = z i := by
  unfold centered
  rw [← total_sub,← total_δ d h z]
  apply total_congr
  intro j _
  by_cases a : i = j
  · subst j; simp [bit,mark]; grind
  simp [bit,mark,δ_zero a,a]; grind

theorem single_moment (d : G.Nodup) (h : i ∈ G) (z : α → Rat) (m : Nat) :
    let S := c.centered G z
    let P := c.selectors G
    P.avg (fun x => (bit x i-c.p)*z i*S x^(2*m+1)) ≤
      (2*(m : Rat)+1)*(z i*z i)*P.avg (fun x => S x^(2*m)) := by
  let S := c.centered G z
  dsimp only
  rw [← Draw.scale]
  apply c.bound h
  intro x
  have t := conditional_power m (S (mark i true x)) (S (mark i false x)) c.nn c.le
  rw [show S (mark i true x)-S (mark i false x) = z i from c.change d h z x] at t
  unfold S at t
  unfold refresh; dsimp only
  rw [show bit (mark i false x) i = 0 by simp [bit,mark],
      show bit (mark i true x) i = 1 by simp [bit,mark]]
  grind

theorem step (d : G.Nodup) (z : α → Rat) (m : Nat) :
    let S := c.centered G z
    let P := c.selectors G
    P.avg (fun x => S x^(2*(m+1))) ≤
      (2*(m : Rat)+1)*dot G z z*P.avg (fun x => S x^(2*m)) := by
  let S := c.centered G z
  let P := c.selectors G
  let f (x : α → Bool) (i : α) := (bit x i-c.p)*z i*S x^(2*m+1)
  have e (x : α → Bool) : S x^(2*(m+1)) = total G (f x) := by
    unfold f
    rw [total_mul,show 2*(m+1) = 2*m+1+1 by omega,Rat.pow_succ,Rat.mul_comm]
    rfl
  change P.avg (fun x => S x^(2*(m+1))) ≤ (2*(m : Rat)+1)*dot G z z*P.avg (fun x => S x^(2*m))
  rw [P.congr (f := fun x => S x^(2*(m+1))) (fun x _ => e x),P.sum,dot,
    ← mul_total,← total_mul]
  exact total_mono fun i hi => c.single_moment d hi z m

theorem even_moment (d : G.Nodup) (z : α → Rat) (m : Nat) :
    (c.selectors G).avg (fun x => c.centered G z x^(2*m)) ≤
      (2*(m : Rat)*dot G z z)^m := by
  induction m with
  | zero =>
    simp only [Nat.mul_zero,Rat.pow_zero,Draw.const]
    exact Rat.le_refl
  | succ m ih =>
    have p : 0 ≤ (m : Rat) := Rat.natCast_nonneg
    have q := dot_nonneg G z
    have u : 0 ≤ 2*(m : Rat)*dot G z z := Rat.mul_nonneg (by grind) q
    have v := Rat.mul_le_mul_of_nonneg_right
      (show 2*(m : Rat)+1 ≤ 2*((m+1 : Nat) : Rat) by rw [Rat.natCast_add,Rat.natCast_ofNat]; grind) q
    have b := pow_base u (Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (by grind) q) v) m
    refine Rat.le_trans (c.step d z m) ?_
    conv => rhs; rw [Rat.pow_succ,Rat.mul_comm]
    exact mul_mono (Rat.mul_nonneg (by grind) q)
      (Draw.nonneg _ (fun x _ => even_nonneg _ _)) v (Rat.le_trans ih b)

end FJ.MaxDet.Coin
