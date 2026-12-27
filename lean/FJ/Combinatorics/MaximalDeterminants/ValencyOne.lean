import FJ.Combinatorics.MaximalDeterminants.FewNeighbors

/-! The restriction has adjacent inner products ±4. A four-row congruence
divides these by four, forcing the common degree to be one. -/

namespace FJ.MaxDet.Band

variable {α β : Type} [DecidableEq α] [DecidableEq β] {I : List α} {J : List β}
  {H : Matrix α β} {n a : Rat} {i k l r : α}

theorem Valency.spare (g : Valency I J H n a) (hi : i ∈ I) (hk : k ∈ I) :
    ∃ r ∈ I, 0 < rowCost I (quarter J H n) r ∧
      coupling I J H n i r = 0 ∧ coupling I J H n k r = 0 := by
  apply Classical.byContradiction
  intro t
  let A := quarter J H n
  have f (r : α) (hr : r ∈ I) :
      rowCost I A r ≤ 4*(paths I A i r+paths I A k r) := by
    have vi := paths_nonneg I A i r
    have vk := paths_nonneg I A k r
    have v : rowCost I A r ≤ 4 := Rat.le_trans (g.row_le hr) g.at_most_four
    by_cases w : coupling I J H n i r = 0
    · by_cases z : coupling I J H n k r = 0
      · have : rowCost I A r ≤ 0 := Rat.not_lt.mp fun y => t ⟨r,hr,y,w,z⟩
        grind
      have : 1 ≤ paths I A k r := g.path_count hk hr z
      grind
    have : 1 ≤ paths I A i r := g.path_count hi hr w
    grind
  have u := total_mono f
  unfold A at u
  rw [cost_sum,g.tight,mul_total,total_add] at u
  have := g.path_total hi
  have := g.path_total hk
  have := g.large
  grind

theorem Valency.perp (g : Valency I J H n a) (hi : i ∈ I) (hk : k ∈ I)
    (e : quarter J H n i k ≠ 0) (v : coupling I J H n i r = 0) :
    gram J (restricted I J H n) k r = 0 := by
  rw [g.active_inner hi hk e] at v
  exact (Rat.mul_eq_zero.mp v).resolve_left (fun h => (Rat.ne_of_gt g.aPos) ((Rat.mul_eq_zero.mp h).resolve_left e))

theorem half_pair {x y : Rat} (a : Sign x) (b : Sign y) : Integral ((x+y)/2) := by
  rcases a with rfl|rfl <;> rcases b with rfl|rfl
  · rw [show ((1 : Rat)+1)/2 = 1 by grind]; exact .one
  · rw [show ((1 : Rat)+ -1)/2 = 0 by grind]; exact .zero
  · rw [show ((-1 : Rat)+1)/2 = 0 by grind]; exact .zero
  rw [show ((-1 : Rat)+ -1)/2 = -1 by grind]; exact Sign.integral (.inr rfl)

theorem Valency.four_rows (g : Valency I J H n a) (hi : i ∈ I) (hk : k ∈ I)
    (hl : l ∈ I) (hr : r ∈ I)
    (p : 0 < rowCost I (quarter J H n) i) (q : 0 < rowCost I (quarter J H n) k)
    (s : 0 < rowCost I (quarter J H n) l) (t : 0 < rowCost I (quarter J H n) r) :
    let P := restricted I J H n
    ∃ b : Rat, Integral b ∧ gram J P i k + gram J P i r +
      gram J P l k + gram J P l r = 4*(a*b) := by
  intro P
  let f (j : β) := ((P i j + P l j)/2)*((P k j + P r j)/2)
  have z (j : β) (hj : j ∈ J) : Integral (f j) := by
    unfold f P restricted
    split
    · rw [show ((0 : Rat) + 0)/2 = 0 by grind]; exact Integral.zero.mul .zero
    exact (half_pair (g.signs i hi j hj) (g.signs l hl j hj)).mul
      (half_pair (g.signs k hk j hj) (g.signs r hr j hj))
  have u (j : β) (_ : j ∈ J) (e : f j ≠ 0) : 0 < rowCost J (quarter I (transpose H) n) j := by
    have := cost_nonneg J (quarter I (transpose H) n) j
    unfold f P restricted at e
    split at e <;> grind
  have c (w : β) (hw : w ∈ J) (j : β) (hj : j ∈ J) (d : β) (hd : d ∈ J)
      (x : quarter I (transpose H) n w j ≠ 0) (y : quarter I (transpose H) n w d ≠ 0) :
      f j = f d := by
    have v₁ := g.fiber_pair hi hk p q hw hj hd x y
    have v₂ := g.fiber_pair hi hr p t hw hj hd x y
    have v₃ := g.fiber_pair hl hk s q hw hj hd x y
    have v₄ := g.fiber_pair hl hr s t hw hj hd x y
    dsimp only at v₁ v₂ v₃ v₄
    unfold f P; grind
  obtain ⟨b,hb,e⟩ := g.transposed.group_total J.length (K := J) (Nat.le_refl _) f
    (fun _ hj _ => hj) z u c
  refine ⟨b,hb,?_⟩
  rw [← e]
  simp only [gram_at,dot,← total_add,← mul_total]
  exact total_congr fun _ _ => by unfold f; grind

theorem Valency.one (g : Valency I J H n a) : a = 1 := by
  obtain ⟨i,hi,k,hk,e⟩ := g.one_edge
  have d : quarter J H n k i ≠ 0 := by rwa [quarter_symm J H n k i]
  obtain ⟨l,hl,s,v,_⟩ := g.spare hi hi
  obtain ⟨m,hm,o⟩ := cost_neighbor s
  obtain ⟨r,hr,t,w,u⟩ := g.spare hk hm
  obtain ⟨b,hb,y⟩ := g.four_rows hi hk hl hr (dot_pos hk e) (dot_pos hi d) s t
  rw [g.adjacent hi hk e,g.perp hk hi d w,gram_symm J _ l k,g.perp hi hk e v,
    g.perp hm hl (by rwa [quarter_symm J H n m l]) u] at y
  have z : a*b = quarter J H n i k := by grind
  have f := (g.edge hi hk e).square
  rw [← z] at f e
  have b₁ := hb.unit_gap (fun h => e (by rw [h]; grind))
  have a₁ := g.aInt.unit_gap (Rat.ne_of_gt g.aPos)
  have v := Rat.mul_le_mul_of_nonneg_left b₁ (sq_nonneg a)
  have p := g.aPos
  have w : a*a = 1 := by grind
  rcases Sign.of_sq w with h|h <;> grind

end FJ.MaxDet.Band
