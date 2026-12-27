import FJ.Combinatorics.HadamardOrders.Rules

/-! Exact packet lengths from the two arithmetic representations in the section on recovery.
The distribution and the existence of the representations are not assumed as axioms. -/
namespace Skew.Derives
variable {u a b i j k l d x y z m : Nat}

theorem raise_excess (F : Derives false u (2^i*a)) (h : i ≤ k) :
    Derives false u (2^k*a) := by
  induction h with
  | refl => exact F
  | step _ ih => rw [Nat.pow_succ',Nat.mul_assoc]; exact ih.double

theorem dyadic (k : Nat) : Derives false 1 (2^k) := by
  induction k with
  | zero => exact seed
  | succ k ih => rw [Nat.pow_succ']; exact ih.double

theorem translate (F : Derives false u (2^i*a)) :
    Derives false (u+2) (2^i*(1+2*a)) := by
  have e : 2*(2^i*a)+2^i = 2^i*(1+2*a) := by grind
  rw [← e]
  exact F.insert (dyadic i)

theorem initial (B : Derives false u (2*b)) (W : Derives false u (2^i*x))
    (h : i ≤ k) :
    Derives false (u+2) (4*b*(1+2^(k+1)*x)) := by
  have t := B.product ((W.raise_excess h).insert seed)
  rw [Nat.max_eq_right (by omega)] at t
  rw [show 4*b*(1+2^(k+1)*x) = 2*(2*b)*(2*(2^k*x)+1) by rw [Nat.pow_succ];grind]
  exact t

/-- Write R = k+1, the three input excesses as i,j,l, and c = 2^d. -/
theorem three (B : Derives false u (2*b)) (W : Derives false u (2^i*x))
    (U : Derives false u (2^j*y)) (V : Derives false u (2^l*z))
    (hx : i ≤ k) (hy : j ≤ k+2) (hz : l ≤ k+2+d)
    (e : m = b*(1+2^(k+1)*x)+2^(k+1)*y+2^(k+1)*2^d*z) :
    Derives false (3*u+4) (4*m) := by
  have t := (V.raise_excess hz).insert ((U.raise_excess hy).insert (initial B W hx))
  rw [show u+(u+(u+2)+1)+1 = 3*u+4 by omega] at t
  have h : 4*m = 2*(2^(k+2+d)*z) +
      (2*(2^(k+2)*y)+4*b*(1+2^(k+1)*x)) := by
    rw [e,Nat.pow_add _ (k+2) d,Nat.pow_succ _ (k+1)]; grind
  rwa [h]

theorem two (B : Derives false u (2*b)) (W : Derives false u (2^i*x))
    (U : Derives false u (2^j*y)) (V : Derives false u (2^l*z))
    (hx : i ≤ k) (h : j+l+1 ≤ k+2+d)
    (e : m = b*(1+2^(k+1)*x)+2^(k+1)*2^d*y*(1+2*z)) :
    Derives false (2*u+5) (4*m) := by
  have t := U.product V.translate
  rw [Nat.max_eq_right (by omega),show 2*(2^j*y)*(2^l*(1+2*z)) =
      2^(j+l+1)*(y*(1+2*z)) by rw [Nat.pow_succ,Nat.pow_add];grind] at t
  have g := (t.raise_excess h).insert (initial B W hx)
  rw [show u+2+(u+2)+1 = 2*u+5 by omega] at g
  have p : 4*m = 2*(2^(k+2+d)*(y*(1+2*z))) + 4*b*(1+2^(k+1)*x) := by
    rw [e,Nat.pow_add _ (k+2) d,Nat.pow_succ _ (k+1)]; grind
  rwa [p]

theorem exact_length (F : Derives false u (4*m)) (pos : 1 ≤ a) (le : a ≤ 8) :
    Derives false (u+9) (8*m+a) := by
  rw [show 8*m+a = 2*(4*m)+a by omega]
  exact F.insert ((any_length a pos).widen le)

#print axioms three
#print axioms two
end Skew.Derives
