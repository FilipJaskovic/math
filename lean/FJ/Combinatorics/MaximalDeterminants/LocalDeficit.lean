import FJ.Combinatorics.MaximalDeterminants.GridBarrier
import FJ.Combinatorics.MaximalDeterminants.SwitchPair
import FJ.Combinatorics.MaximalDeterminants.Deficit

/-! Determinant loss throughout the Hamming ball, including for its centre. -/

namespace FJ.MaxDet

variable {α β γ η : Type} {I : List α} {J : List β} {H S : Matrix α β}

theorem changed_energy (g : Signs H I J) (u : Signs S I J) :
    energy I J (subM H S) = 4*(switches I J H S).length := by
  have t : subM H S = (fun i j => 2*switchPart H S i j) := by
    funext i j; unfold subM switchPart; grind
  rw [t,energy_scaled,switch_energy g u]; grind

namespace Recovery.Grid

variable [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq η]
  {q : Grid α β γ η} {x : Bits} {w b K t : Rat} {h a M : Nat}

theorem Valid.local_energy (g : q.Valid w b) (hx : x.length = q.count) (good : q.Good a h M x)
    (s : Scale q.n w b K t a h M) (gap : t ≤ q.gap)
    (p : 1 ≤ K) (z : 1000000000000*K*K ≤ q.n)
    (c : Signs H q.I q.J) (d : 4*(switches q.I q.J H (q.S x)).length ≤ K*q.n) :
    q.n*(t*t) ≤ gramError q.I q.J H (fun _ => q.n) := by
  have u := g.approx x hx
  have e : Edit q.I q.J (q.S x) q.n b q.I [] q.J [] H K :=
    ⟨⟨u,by simp,by simp⟩,fun i hi j hj => (c i hi j hj).integral,
      by rw [changed_energy c u.signs]; exact d,p,by simpa [Rat.add_zero] using z⟩
  by_cases f : energy q.I q.I (hollow (gram q.J H)) ≤ b*b
  · have m := e.wide s.accurate (by rw [u.col_size]; have := u.pos; grind) f
    have l := g.transfer hx good m s.size s.length s.pay (r := q.cutoff-2*t) (t := 2*t)
      (by unfold cutoff; unfold Grid.gap at gap; have := u.pos; grind)
      (by have := s.nn; grind) (by grind) (fun _ => q.n) [] (by simp; have := u.pos; grind)
      (fun _ _ _ => by unfold cutoff; unfold Grid.gap at gap; grind)
    grind
  have := off_error q.I q.J H (fun _ => q.n)
  have := s.magnitude; grind

theorem Valid.local_deficit (g : q.Valid w b) (hx : x.length = q.count) (good : q.Good a h M x)
    (s : Scale q.n w b K t a h M) (gap : t ≤ q.gap)
    (p : 1 ≤ K) (z : 1000000000000*K*K ≤ q.n)
    (c : Signs H q.I q.J) (d : 4*(switches q.I q.J H (q.S x)).length ≤ K*q.n) :
    t*t ≤ 4*q.n*deficit q.I q.J H := by
  have e := g.local_energy hx good s gap p z c d
  have u := g.approx x hx
  have v := u.pos
  have y : 0 < q.J.length := Rat.natCast_pos.mp (by rw [u.col_size]; exact v)
  have r := normalized_energy q.I q.J H y
  rw [u.col_size] at r
  let z := t*t/(4*q.n)
  have a : 4*(q.n : Rat)*z = t*t := by unfold z; grind
  have m : t*t ≤ q.n/2 := by
    have f := mul_mono (by have := u.nn; grind) (by have := u.nn; grind) s.accurate s.accurate
    have := s.magnitude
    have := sq_nonneg b
    exact Rat.le_of_mul_le_mul_left (by grind) v
  have h := c.deficit_barrier u.rows y (a := z)
    (Rat.le_of_mul_le_mul_left (by grind) (show 0 < 4*(q.n : Rat) by grind))
    (Rat.le_of_mul_le_mul_right (by have := congrArg (fun x : Rat => x*q.n) a; grind)
      (Rat.mul_pos v v))
  have := Rat.mul_le_mul_of_nonneg_left h (show 0 ≤ 4*(q.n : Rat) by grind)
  grind

end Recovery.Grid
end FJ.MaxDet
