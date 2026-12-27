import FJ.Combinatorics.MaximalDeterminants.Grid

/-! Freezing the signs on the lines read by a fixed guess. -/

namespace FJ.MaxDet.Recovery.Grid

variable {α β γ η : Type} [DecidableEq γ] [DecidableEq η]
  (q : Grid α β γ η) (y : Guess α β η)

def exposed (p : γ × η) := decide (p.1 ∈ y.sampled.map q.row) || y.test p.2

def seen := y.sampled.flatMap (fun i => slice q.I q.row (q.row i))

def vary (z x : Bits) := splice (q.exposed y) q.cells z x

variable {q y} {w b : Rat} {x z : Bits}

omit [DecidableEq η] in
theorem mem_seen {i : α} (hi : i ∈ q.I) :
    i ∈ q.seen y ↔ q.row i ∈ y.sampled.map q.row := by
  simp [seen,hi,eq_comm]

theorem seen_length (g : q.Common w) (t : y.sampled ⊆ q.I) :
    ((q.seen y).length : Rat) ≤ y.sampled.length*w := by
  have v := total_mono fun i hi => g.rows.size _ (g.rows.all i (t hi))
  rw [total_const] at v
  have a := total_flat y.sampled (fun i => slice q.I q.row (q.row i)) (fun _ => 1)
  simp only [total_const,Rat.mul_one] at a
  unfold seen
  rw [a]; exact v

theorem vary_size (q : Grid α β γ η) (y : Guess α β η) (hz : z.length = q.count)
    (hx : x.length = q.count) : (q.vary y z x).length = q.count :=
  splice_length _ hz hx

theorem known (g : q.Common w) (hz : z.length = q.count) (hx : x.length = q.count)
    {i : α} (hi : i ∈ q.I) {j : β} (hj : j ∈ q.J)
    (e : i ∈ y.sampled ∨ j ∈ y.columns q.J q.col) :
    q.S (q.vary y z x) i j = q.S z i j := by
  have u := g.subI hi
  have v := g.subJ hj
  have s := q.vary_size y hz hx
  by_cases f : i ∈ q.U ∨ j ∈ q.V
  · exact (g.fixed _ _ s hz i u j v f).2
  have m : q.exposed y (q.row i,q.col j) = true := by
    rcases e with a|a
    · simp [exposed,List.mem_map.mpr ⟨i,a,rfl⟩]
    simp [exposed,(List.mem_filter.mp a).2]
  rw [(g.same _ s i u (by grind) j v (by grind)).2,(g.same _ hz i u (by grind) j v (by grind)).2,
    pattern,pattern,vary,read_splice _ hz hx,if_pos m]

theorem unknown (g : q.Common w) (hz : z.length = q.count) (hx : x.length = q.count)
    {i : α} (hi : i ∈ q.A) (a : i ∉ q.U++q.seen y)
    {j : β} (hj : j ∈ q.B) (d : j ∉ q.V++y.columns q.J q.col) :
    q.H (q.vary y z x) i j = -q.H (q.vary y z (reverseSigns x)) i j := by
  simp only [List.mem_append,not_or] at a d
  have p := g.insideI i hi a.1
  have r := g.insideJ j hj d.1
  have m : q.exposed y (q.row i,q.col j) ≠ true := by
    have e : q.row i ∉ y.sampled.map q.row := fun t => a.2 ((mem_seen p).mpr t)
    have f : y.test (q.col j) ≠ true := fun t => d.2 (List.mem_filter.mpr ⟨r,t⟩)
    simp [exposed,e,f]
  have u : (reverseSigns x).length = q.count := by simp [reverseSigns,hx]
  rw [(g.same _ (q.vary_size y hz hx) i hi a.1 j hj d.1).1,
      (g.same _ (q.vary_size y hz u) i hi a.1 j hj d.1).1,pattern,pattern,vary,vary,
      read_splice _ hz hx,read_splice _ hz u,if_neg m,if_neg m,
      read_reverse (g.included i hi a.1 j hj d.1) hx]
  grind

end FJ.MaxDet.Recovery.Grid
