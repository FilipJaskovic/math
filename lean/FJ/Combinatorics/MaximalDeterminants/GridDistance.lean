import FJ.Combinatorics.MaximalDeterminants.BitDistance

/-! A changed bit contributes the entire area of its controlled rectangle. -/

namespace FJ.MaxDet.Recovery.Grid

variable {α β γ η : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq η]
  {q : Grid α β γ η} {x y : Bits} {w b : Rat}

def spot (q : Grid α β γ η) (i : α) (j : β) (p : γ × η) :=
  if i ∈ q.U ∨ j ∈ q.V then 0 else δ (q.row i,q.col j) p

def area (q : Grid α β γ η) (p : γ × η) :=
  total q.I fun i => total q.J fun j => q.spot i j p

structure Large (q : Grid α β γ η) : Prop where
  unique : q.cells.Nodup
  large : ∀ p ∈ q.cells, q.n ≤ q.area p

theorem Valid.cell (g : q.Valid w b) (d : q.Large)
    (a : x.length = q.count) (c : y.length = q.count) {i : α} (hi : i ∈ q.I) {j : β} (hj : j ∈ q.J) :
    tick (q.S x i j ≠ q.S y i j) =
      total q.cells (fun p => q.spot i j p*tick (readSign q.cells x p ≠ readSign q.cells y p)) := by
  have u := g.subI hi
  have v := g.subJ hj
  by_cases e : i ∈ q.U ∨ j ∈ q.V
  · rw [tick_no (p := q.S x i j ≠ q.S y i j) (fun n => n (g.fixed x y a c i u j v e).2)]
    simp [spot,e]
  obtain ⟨f,r⟩ := not_or.mp e
  have h := g.included i u f j v r
  have y₁ := (g.same x a i u f j v r).2
  have y₂ := (g.same y c i u f j v r).2
  have ne : q.left i (q.col j)*q.right (q.row i) j ≠ 0 := by
    have := (g.approx x a).signs i hi j hj
    unfold Sign at this
    unfold pattern at y₁; grind
  simp only [spot,if_neg e]
  rw [total_δ d.unique h (fun p => tick (readSign q.cells x p ≠ readSign q.cells y p)),
    y₁,y₂,pattern,pattern]
  congr 1; apply propext; grind

theorem Valid.distance (g : q.Valid w b) (d : q.Large) (a : x.length = q.count)
    (c : y.length = q.count) : q.n*(flips x y : Rat) ≤ hamming q.I q.J (q.S x) (q.S y) := by
  let f := fun p => tick (readSign q.cells x p ≠ readSign q.cells y p)
  have t : hamming q.I q.J (q.S x) (q.S y) = total q.cells (fun p => q.area p*f p) := by
    unfold hamming dist
    refine Eq.trans (total_congr fun _ hi => total_congr fun _ hj => g.cell d a c hi hj) ?_
    have h (i : α) : total q.J (fun j => total q.cells (fun p => q.spot i j p*f p)) =
        total q.cells (fun p => total q.J (fun j => q.spot i j p*f p)) := total_comm _ _ _
    rw [total_congr (fun i _ => h i),total_comm]
    apply total_congr
    intro p _
    unfold area
    simp only [total_mul]
  rw [t,← flips_read d.unique a c,dist,← mul_total]
  exact total_mono fun p hp => Rat.mul_le_mul_of_nonneg_right (d.large _ hp) tick_nn

end FJ.MaxDet.Recovery.Grid
