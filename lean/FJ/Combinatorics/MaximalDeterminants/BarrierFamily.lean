import FJ.Combinatorics.MaximalDeterminants.Robust

/-! A finite criterion for simultaneous resistance and separation, including
the two possible orientations of every equivalence. -/

namespace FJ.MaxDet.Recovery

variable {α γ η : Type} [DecidableEq α] [DecidableEq γ] [DecidableEq η]
  {q : Grid α α γ η} {w b K t u : Rat} {a h M k m : Nat}

def Similar (I J : List α) (u : Rat) (H S : Matrix α α) : Prop :=
  Nearby I J S H u ∨ Nearby I J S (transpose H) u

namespace Grid

theorem Valid.similar_mass (g : q.Valid w b) (same : q.J = q.I) (d : q.Large)
    (a : 3*b ≤ q.n) (s : Enough q.n k) (p : 0 < u) (l : 528*u ≤ q.count)
    (x : Bits) (h : x.length = q.count) :
    cube q.count (fun y => tick (Similar q.I q.J u (q.S x) (q.S y))) ≤ 2*q.price k := by
  have t := g.approx x h
  have v := g.near_mass d a s p l t
  have z := t.transposed
  rw [same] at z
  have r := g.near_mass d a s p l (H := transpose (q.S x)) (by rw [same]; exact z)
  have f := cube_mono (n := q.count) (fun y _ => tick_union
    (p := Nearby q.I q.J (q.S y) (q.S x) u) (q := Nearby q.I q.J (q.S y) (transpose (q.S x)) u))
  rw [cube_add] at f
  unfold Similar; grind

/-- All input inequalities are finite. The analytic construction supplies
the grid and scales. The choice of an entire separated family, all guesses,
and the lower bounds for every allowed perturbation are conclusions. -/
theorem Valid.theoremC (g : q.Valid w b) (same : q.J = q.I) (d : q.Large)
    (s : Scale q.n w b K t a h M) (l : t ≤ q.gap)
    (v : 1 ≤ K) (z : 1000000000000*K*K ≤ q.n)
    (e : Enough q.n k) (p : 0 < u) (f : 528*u ≤ q.count)
    (cost : q.codeCount a h M*(99/100 : Rat)^q.n + m*(2*q.price k) < 1) :
    ∃ L : List (Matrix α α), L.length = m ∧ (∀ S ∈ L, Robust q.I q.J S K t b) ∧
      L.Pairwise (fun H S => ¬ Similar q.I q.J u H S) := by
  have c : 3*b ≤ q.n := by have := s.accurate; have : 0 ≤ (q.n : Rat) := Rat.natCast_nonneg; grind
  have nn : 0 ≤ q.price k := Rat.mul_nonneg Rat.natCast_nonneg (Rat.pow_nonneg (by grind))
  obtain ⟨L,hL,r,y⟩ := cube_packing (close := fun x y => Similar q.I q.J u (q.S x) (q.S y))
    (g.both s.few M) (fun x hx _ => g.similar_mass same d c e p f x hx)
    (by grind) m cost
  refine ⟨L.map q.S,by rw [List.length_map,hL],?_,List.pairwise_map.mpr y⟩
  intro S h
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
  exact g.robust s l v z (r x hx).1 (r x hx).2

end Grid
end FJ.MaxDet.Recovery
