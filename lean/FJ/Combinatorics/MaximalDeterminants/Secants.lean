import FJ.Combinatorics.MaximalDeterminants.Expectation

/-! A rational secant inequality for odd powers. It bounds one conditional
moment without exponential moments or a real-valued logarithm. -/

namespace FJ.MaxDet

variable {a b x y r p : Rat}

theorem AbsLe.pow (h : AbsLe x r) (m : Nat) : AbsLe (x^m) (r^m) := by
  induction m with
  | zero => rw [Rat.pow_zero,Rat.pow_zero]; exact .self (by decide)
  | succ m ih => rw [Rat.pow_succ,Rat.pow_succ]; exact ih.mul h

theorem AbsLe.secant (u : AbsLe x r) (v : AbsLe y r) (w : AbsLe (x-y) a)
    (m : Nat) : AbsLe (x^(m+1)-y^(m+1)) ((m+1 : Rat)*r^m*a) := by
  induction m with
  | zero => simpa [Rat.zero_add,Rat.one_mul,Rat.mul_one]
  | succ m ih =>
    have t := (ih.mul u).add ((v.pow (m+1)).mul w)
    rw [show (x^(m+1)-y^(m+1))*x+y^(m+1)*(x-y) = x^(m+1+1)-y^(m+1+1) by
      rw [Rat.pow_succ x (m+1),Rat.pow_succ y (m+1)]; grind] at t
    apply t.mono
    rw [Rat.natCast_add,Rat.natCast_ofNat,Rat.pow_succ r]; grind

theorem even_power (x : Rat) (m : Nat) : x^(2*m) = (x*x)^m := by
  rw [pow_times,Rat.pow_succ x 1,Rat.pow_one]

theorem even_nonneg (x : Rat) (m : Nat) : 0 ≤ x^(2*m) := by
  rw [even_power]; exact Rat.pow_nonneg (sq_nonneg _)

theorem dominate_both (x y : Rat) :
    ∃ r : Rat, AbsLe x r ∧ AbsLe y r ∧ (r*r = x*x ∨ r*r = y*y) := by
  rcases Rat.le_total (a := x*x) (b := y*y) with t|t
  · rcases Rat.le_total (a := 0) (b := y) with q|q
    · exact ⟨y,abs_square q t,.self q,.inr rfl⟩
    exact ⟨-y,abs_square (by grind) (by grind),by unfold AbsLe; grind,.inr (by grind)⟩
  rcases Rat.le_total (a := 0) (b := x) with q|q
  · exact ⟨x,.self q,abs_square q t,.inl rfl⟩
  exact ⟨-x,by unfold AbsLe; grind,abs_square (by grind) (by grind),.inl (by grind)⟩

theorem conditional_power (m : Nat) (x y : Rat) (s : 0 ≤ p) (t : p ≤ 1) :
    p*(1-p)*((x-y)*(x^(2*m+1)-y^(2*m+1))) ≤
      ((2*m : Rat)+1)*((x-y)*(x-y))*(p*x^(2*m)+(1-p)*y^(2*m)) := by
  obtain ⟨r,u,v,f⟩ := dominate_both x y
  obtain ⟨a,w,_,z⟩ := dominate_both (x-y) (x-y)
  have e : a*a = (x-y)*(x-y) := by grind
  have g := (w.mul (u.secant v w (2*m))).2
  rw [Rat.natCast_mul,Rat.natCast_ofNat] at g
  have d : 0 ≤ 1-p := by grind
  have h : p*(1-p)*r^(2*m) ≤ p*x^(2*m)+(1-p)*y^(2*m) := by
    have ax := even_nonneg x m
    have ay := even_nonneg y m
    have i := Rat.mul_nonneg s ax
    have j := Rat.mul_nonneg d ay
    rcases f with f|f
    · rw [even_power r,f,← even_power]
      have := Rat.mul_nonneg (sq_nonneg p) ax; grind
    rw [even_power r,f,← even_power]
    have := Rat.mul_nonneg (sq_nonneg (1-p)) ay; grind
  refine Rat.le_trans (Rat.mul_le_mul_of_nonneg_left g (Rat.mul_nonneg s d)) ?_
  rw [show p*(1-p)*(a*((2*(m : Rat)+1)*r^(2*m)*a)) =
    (2*(m : Rat)+1)*(a*a)*(p*(1-p)*r^(2*m)) by grind,e]
  exact Rat.mul_le_mul_of_nonneg_left h (Rat.mul_nonneg
    (by have : 0 ≤ (m : Rat) := Rat.natCast_nonneg; grind) (sq_nonneg _))

end FJ.MaxDet
