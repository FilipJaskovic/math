import FJ.Combinatorics.MaximalDeterminants.CloseRows

/-! The distance-two alternative and its symmetry under transposition. -/

namespace FJ.MaxDet

variable {α β : Type} [DecidableEq α] [DecidableEq β] {I K T : List α} {J : List β}
  {H : Matrix α β} {n : Rat} {i k : α} {j l : β} {x y : β → Rat}

theorem flip_row (H : Matrix α β) (i : α) (j : β) :
    flip H i j i = changeSign (H i) j := by
  funext k; simp [flip_at,changeSign]

theorem flip_else (H : Matrix α β) (j : β) (q : i ≠ k) : flip H i j k = H k := by
  funext l; simp [flip_at,q]

theorem flip_transposed (H : Matrix α β) (i : α) (j : β) :
    transpose (flip H i j) = flip (transpose H) j i := by
  funext k l; simp [transpose,flip_at,and_comm]

theorem flip_cancel (H : Matrix α β) (i : α) (j : β) : flip (flip H i j) i j = H := by
  funext k l; simp only [flip_at]; split <;> grind

theorem flip_commute (H : Matrix α β) (i k : α) (j l : β) :
    flip (flip H i j) k l = flip (flip H k l) i j := by
  funext a b; simp only [flip_at]; split <;> split <;> grind

theorem dot_changeSign (e : J.Nodup) (hj : j ∈ J) (x y : β → Rat) :
    dot J (changeSign x j) y = dot J x y - 2*x j*y j := by
  have f (k : β) (_ : k ∈ J) :
      changeSign x j k*y k = x k*y k - δ j k*(2*x k*y k) := by
    by_cases v : j = k
    · subst k; rw [changeSign,if_pos rfl,δ_self]; grind
    rw [changeSign,if_neg v,δ_zero v]; grind
  rw [dot,total_congr f,total_sub,total_δ e hj (fun k => 2*x k*y k)]
  rfl

namespace Band

inductive WithinTwo (I : List α) (J : List β) (H : Matrix α β) : Prop
  | exactH (g : Hadamard I J H)
  | one {i : α} {j : β} (hi : i ∈ I) (hj : j ∈ J) (g : Hadamard I J (flip H i j))
  | two {i k : α} {j l : β} (hi : i ∈ I) (hk : k ∈ I) (hj : j ∈ J) (hl : l ∈ J)
      (ne : ¬ (i = k ∧ j = l)) (g : Hadamard I J (flip (flip H i j) k l))

theorem WithinTwo.transposed (w : WithinTwo I J H) (g : Shape I J H n) :
    WithinTwo J I (transpose H) := by
  cases w with
  | exactH h => exact .exactH (h.transposed g.rows g.cols g.equal g.width_pos)
  | one hi hj h =>
    exact .one hj hi (by rw [← flip_transposed]; exact h.transposed g.rows g.cols g.equal g.width_pos)
  | two hi hk hj hl ne h =>
    refine .two hj hl hi hk (by grind) ?_
    rw [← flip_transposed,← flip_transposed]
    exact h.transposed g.rows g.cols g.equal g.width_pos

omit [DecidableEq β] in
theorem Shape.inner_small (g : Shape I J H n) (h : High I J H n) (hi : i ∈ I) (hk : k ∈ I)
    (d : i ≠ k) : AbsLe (dot J (H i) (H k)) (2*n/15) := by
  let A := dev J H n
  have a := term_le_total (l := I) (f := rowCost I A) (fun _ _ => cost_nonneg _ _ _) hi
  have b := term_le_total (l := I) (f := fun j => A i j*A i j) (fun _ _ => sq_nonneg _) hk
  have v := Rat.le_trans b (Rat.le_trans a (g.small h))
  have p := g.pos
  have t : A i k = dot J (H i) (H k) := by unfold A dev subM diag; rw [δ_zero d,gram_at]; grind
  rw [← t]
  exact ⟨by have := sq_le (a := -A i k) (b := 2*n/15) (by grind) (by grind); grind,
    sq_le v (by grind)⟩

theorem Shape.changes_small (g : Shape I J H n) (h : High I J H n) (hi : i ∈ I)
    (hk : k ∈ I) (d : i ≠ k) (hj : j ∈ J) (hl : l ∈ J) :
    AbsLe (dot J (changeSign (H i) j) (changeSign (H k) l)) (2*n/15+4) := by
  rw [dot_changeSign g.cols hj,dot_comm J (H i),dot_changeSign g.cols hl,dot_comm J (H k)]
  have t := (g.signs k hk l hl).mul (g.signs i hi l hl)
  have f : Sign (changeSign (H k) l j) := by
    have := g.signs k hk j hj; unfold changeSign Sign; unfold Sign at this; split <;> grind
  have v := (g.signs i hi j hj).mul f
  have y := g.inner_small h hi hk d
  unfold AbsLe at y ⊢
  rcases t with t|t <;> rcases v with v|v <;> grind

theorem Shape.collision (g : Shape I J H n) (h : High I J H n) (hi : i ∈ I) (hk : k ∈ I)
    (d : i ≠ k) (r : ∀ j ∈ J, Sign (x j)) (a : Near J x (H i)) (b : Near J x (H k)) : False := by
  obtain ⟨j,hj,s,u,f⟩ := a
  obtain ⟨l,hl,t,v,m⟩ := b
  have w := g.changes_small h hi hk d hj hl
  have q : dot J (changeSign (H i) j) (changeSign (H k) l) = n*(s*t) := by
    rw [dot,total_congr (g := fun _ => s*t) (fun j h₁ => by
      rw [f j h₁,m j h₁]; have := (r j h₁).square; grind),total_const,g.size]
  rw [q] at w
  have := g.large
  rcases u.mul v with u|u <;> rw [u] at w <;> unfold AbsLe at w <;> grind

end Band
end FJ.MaxDet
