import FJ.Combinatorics.MaximalDeterminants.NeighborClasses

/-! Inner products of the restrictions to the active columns. -/

namespace FJ.MaxDet.Band

variable {α β : Type} [DecidableEq α] [DecidableEq β] {I : List α} {J : List β}
  {H : Matrix α β} {n a : Rat} {i k l : α} {u j r : β}

def restricted (I : List α) (J : List β) (H : Matrix α β) (n : Rat) : Matrix α β :=
  fun i j => if rowCost J (quarter I (transpose H) n) j = 0 then 0 else H i j

theorem Valency.active_inner (g : Valency I J H n a) (hi : i ∈ I) (hk : k ∈ I)
    (e : quarter J H n i k ≠ 0)  :
    coupling I J H n i l = quarter J H n i k * a * gram J (restricted I J H n) k l := by
  rw [coupling,mm,gram_at,dot,← mul_total]
  apply total_congr
  intro j hj
  rw [g.align hi hk e hj]
  unfold restricted
  rcases g.cCost j hj with h|h
  · simp [h]
  have p := Rat.ne_of_gt g.aPos
  rw [h,if_neg p,if_neg p]; unfold transpose
  grind

theorem Valency.adjacent (g : Valency I J H n a) (hi : i ∈ I) (hk : k ∈ I)
    (e : quarter J H n i k ≠ 0) :
    gram J (restricted I J H n) i k = 4*quarter J H n i k := by
  have v := g.active_inner (l := i) hi hk e
  rw [coupling_eq g.toShape i hi,g.quarter_zero hi,gram_symm J _ k i] at v
  have d : gram I (quarter J H n) i i = a := g.active hi hk e
  rw [d] at v
  have p := g.aPos
  have := (g.edge hi hk e).square
  grind

theorem Valency.fiber_sign (g : Valency I J H n a)
    (hu : u ∈ J) (hj : j ∈ J) (hr : r ∈ J)
    (x : quarter I (transpose H) n u j ≠ 0) (y : quarter I (transpose H) n u r ≠ 0)
    (hi : i ∈ I) (p : 0 < rowCost I (quarter J H n) i) :
    let B := quarter I (transpose H) n
    B u j*restricted I J H n i j = B u r*restricted I J H n i r := by
  have v := (g.transposed.align hu hj x hi).symm.trans (g.transposed.align hu hr y hi)
  have f : rowCost J (quarter I (transpose H) n) j = a :=
    g.transposed.active hj hu (by rwa [quarter_symm I (transpose H) n j u])
  have t : rowCost J (quarter I (transpose H) n) r = a :=
    g.transposed.active hr hu (by rwa [quarter_symm I (transpose H) n r u])
  dsimp only
  unfold restricted; rw [f,t,if_neg (Rat.ne_of_gt g.aPos),if_neg (Rat.ne_of_gt g.aPos)]
  change quarter I (transpose H) n u j * H i j * rowCost I (quarter J H n) i =
     quarter I (transpose H) n u r * H i r * rowCost I (quarter J H n) i at v
  grind

theorem Valency.fiber_pair (g : Valency I J H n a) (hi : i ∈ I) (hk : k ∈ I)
    (p : 0 < rowCost I (quarter J H n) i) (q : 0 < rowCost I (quarter J H n) k)
    (hu : u ∈ J) (hj : j ∈ J) (hr : r ∈ J)
    (x : quarter I (transpose H) n u j ≠ 0) (y : quarter I (transpose H) n u r ≠ 0) :
    let P := restricted I J H n
    P i j*P k j = P i r*P k r := by
  have t := g.fiber_sign hu hj hr x y hi p
  have t₁ := g.fiber_sign hu hj hr x y hk q
  have := (g.transposed.edge hu hj x).square
  have := (g.transposed.edge hu hr y).square
  dsimp only at t t₁ ⊢
  grind

theorem Valency.multiple (g : Valency I J H n a) (hi : i ∈ I) (hk : k ∈ I)
    (p : 0 < rowCost I (quarter J H n) i) (q : 0 < rowCost I (quarter J H n) k) :
    ∃ b : Rat, Integral b ∧ gram J (restricted I J H n) i k = a*b := by
  apply g.transposed.group_total J.length (K := J) (Nat.le_refl _) _
    (fun _ hj _ => hj) _ _ (fun _ hu _ hj _ hr => g.fiber_pair hi hk p q hu hj hr)
  · intro j hj
    unfold restricted
    split
    · exact Integral.zero.mul .zero
    exact ((g.signs i hi j hj).mul (g.signs k hk j hj)).integral
  intro j _ r
  have := cost_nonneg J (quarter I (transpose H) n) j
  unfold restricted at r; split at r <;> grind

end FJ.MaxDet.Band
