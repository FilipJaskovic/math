import FJ.Combinatorics.MaximalDeterminants.GridRank

/-! One tail estimate per message, averaged over the revealed signs. -/

namespace FJ.MaxDet.Recovery.Grid

variable {α β γ η : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq η]
  {q : Grid α β γ η} {y : Guess α β η} {w b : Rat} {h a M : Nat}

def candidates (q : Grid α β γ η) (a h M : Nat) := admissible q.I q.J q.K q.col a h M

omit [DecidableEq β] in
theorem Valid.budget (g : q.Valid w b) (t : y ∈ q.candidates a h M)
    (small : 1000*(h : Rat)*a*w ≤ q.n) :
    8*(q.n/3)+q.n+4*((q.U++q.seen y).length+(q.V++y.columns q.J q.col).length)
      ≤ 4*q.A.length := by
  obtain ⟨len,sub,cols⟩ := admissible_budget t
  have p := seen_length g.toCommon sub
  rw [len,Rat.natCast_mul] at p
  have e : 1000*(q.seen y).length ≤ q.n := Rat.natCast_le_natCast.mp
    (by rw [Rat.natCast_mul,Rat.natCast_ofNat]; grind)
  have := g.coverI; have := g.coverJ
  change 250*(y.columns q.J q.col).length ≤ q.n at cols
  have u : q.n < q.A.length := g.above
  rw [List.length_append,List.length_append]
  omega

theorem Valid.fail (g : q.Valid w b) (t : y ∈ q.candidates a h M)
    (small : 1000*(h : Rat)*a*w ≤ q.n) :
    lowerTail q.count (q.rank a y) (q.n/3) ≤ (99/100 : Rat)^q.n := by
  have u : q.cutoff < q.N := by
    have := Rat.natCast_lt_natCast.mpr g.above
    unfold cutoff; grind
  unfold lowerTail
  rw [show q.count = q.cells.length from rfl,← cube_splice (q.exposed y)]
  refine Rat.le_trans (cube_mono (g := fun _ => (99/100 : Rat)^q.n) ?_) (by rw [cube_const]; exact Rat.le_refl)
  intro z hz
  have v := rank_tail g.da g.size u (fun x => q.H (q.vary y z x)) (q.predicted y a z)
    (fun x hx => g.orth _ (q.vary_size y hz hx))
    (fun x hx => ⟨_,_,g.budget t small,fun _ hi s _ hj d => unknown g.toCommon hz hx hi s hj d⟩)
    (one g.toCommon hz y)
  refine Rat.le_trans (cube_mono ?_) v
  intro x hx
  change (if q.rank a y (q.vary y z x) ≤ q.n/3 then (1:Rat) else 0) ≤ _
  rw [rank,frozen g.toCommon (admissible_budget t).2.1 hz hx a]
  exact Rat.le_refl

end FJ.MaxDet.Recovery.Grid
