import FJ.Combinatorics.MaximalDeterminants.Concentration

/-! Explicit exponential tails and union bounds for sign-controlled matrices. -/

namespace FJ.MaxDet

theorem pow_strict {x y : Rat} (b : 0 ≤ x) (q : x < y) {n : Nat} (h : 0 < n) :
    x^n < y^n := by
  cases n with
  | zero => omega
  | succ n =>
    have u := Rat.mul_le_mul_of_nonneg_right (pow_base b (Rat.le_of_lt q) n) b
    have v := Rat.mul_lt_mul_of_pos_right q (Rat.pow_pos (n := n) (show 0 < y by grind))
    rw [Rat.mul_comm x (y^n),Rat.mul_comm y (y^n)] at v
    rw [Rat.pow_succ,Rat.pow_succ]
    grind

theorem pow_reflect {x y : Rat} {n : Nat} (b : 0 ≤ y) (p : 0 < n) (h : x^n ≤ y^n) : x ≤ y := by
  by_cases a : x ≤ y
  · exact a
  have := pow_strict b (show y < x by grind) p
  grind

theorem tail_arithmetic {n g v : Nat} {p : Rat} (h : n ≤ 2*v) (s : v ≤ 4*g)
    (b : ((4/3 : Rat)^g)*(p*p) ≤ (momentFactor (4/3))^n) :
    p ≤ (99/100 : Rat)^v := by
  let r : Rat := 4/3
  let t := momentFactor r
  let a : Rat := 99/100
  have hr : 1 ≤ r := by unfold r; grind
  have ha : 0 < a := by unfold a; grind
  have ht : 1 ≤ t := by unfold t momentFactor r; grind
  have q : t^8 ≤ r*a^8 := by decide +kernel
  have x := pow_base (x := r^g*(p*p))
    (Rat.mul_nonneg (Rat.pow_nonneg (by grind)) (sq_nonneg p)) b 4
  have u := pow_index ht (show n*4 ≤ 8*v by omega)
  rw [pow_times t n 4,pow_times t 8 v] at u
  have w := Rat.le_trans (Rat.le_trans x u) (pow_base (Rat.pow_nonneg (by grind)) q v)
  have f (c d : Rat) (k : Nat) : (c*d)^k = c^k*d^k := by
    induction k with
    | zero => simp [Rat.pow_zero]
    | succ k ih => rw [Rat.pow_succ,ih,Rat.pow_succ c,Rat.pow_succ d]; grind
  rw [f,← pow_times,show (p*p)^4 = p^8 by
    rw [show p*p = p^2 by rw [Rat.pow_succ p 1,Rat.pow_one],← pow_times],
    f r,show (a^8)^v = (a^v)^8 by rw [← pow_times,Nat.mul_comm,pow_times]] at w
  have m := Rat.mul_le_mul_of_nonneg_right (pow_index hr (show v ≤ g*4 by omega))
    (Rat.pow_nonneg (n := 8) (Rat.le_of_lt (Rat.pow_pos (n := v) ha)))
  exact pow_reflect (Rat.pow_nonneg (Rat.le_of_lt ha)) (show 0 < 8 by decide)
    (Rat.le_of_mul_le_mul_left (Rat.le_trans w m) (Rat.pow_pos (by grind)))

variable {α β γ : Type} [DecidableEq α] {I : List α} {J : List β}

/-- Individual bits control rank-one arrays, possibly with repeated or empty
supports. The exception lines are allowed to depend on the assignment. -/
theorem rank_tail (d : I.Nodup) {n m v : Nat} (hn : n ≤ 2*v) {a b : Rat} (w : b < a)
    (H : Bits → Matrix α β) (R : Matrix α β)
    (orth : ∀ x : Bits, x.length = n → Orthogonal I J (H x) a)
    (rev : ∀ x : Bits, x.length = n → ∃ (U : List α) (V : List β),
      8*m+v+4*(U.length+V.length) ≤ 4*I.length ∧
      ∀ i ∈ I, i ∉ U → ∀ j ∈ J, j ∉ V → H x i j = -H (reverseSigns x) i j)
    (locality : ∀ (u z : Bits) (c e : Bool), u.length+1+z.length = n →
      ∃ (l : α → Rat) (r : β → Rat), ∀ i ∈ I, ∀ j ∈ J,
        H (u ++ c::z) i j - H (u ++ e::z) i j = l i*r j) :
    lowerTail n (fun x => excess I J (addM (H x) R) b) m ≤ (99/100 : Rat)^v := by
  let f := fun x => excess I J (addM (H x) R) b
  apply tail_arithmetic (g := (v+3)/4) hn (by omega)
  apply cube_tail (f := f) _ (by grind)
  · intro x hx
    obtain ⟨U,V,s,p⟩ := rev x hx
    have h := reverse_lines d (orth x hx) (orth (reverseSigns x) (by simp [reverseSigns,hx])) w R U V p
    unfold f; omega
  · intro u z c e l
    obtain ⟨x,y,t⟩ := locality u z c e l
    have h : AgreesOn I J (addM (H (u ++ c::z)) R) (addM (H (u ++ e::z)) R) [x] :=
      rank_one_agrees (y := y) fun i hi j hj => by
        have := t i hi j hj; unfold addM; grind
    exact h.excess_le d b

theorem simultaneous {n m : Nat} (G : List γ) (f : γ → Bits → Nat)
    {r : Rat} (p : ∀ i ∈ G, lowerTail n (f i) m ≤ r) (s : G.length * r < 1) :
    ∃ x : Bits, x.length = n ∧ ∀ i ∈ G, m < f i x := by
  apply Classical.byContradiction
  intro t
  let a := fun x i => if f i x ≤ m then (1 : Rat) else 0
  have h (x : Bits) (hx : x.length = n) : 1 ≤ total G (a x) := by
    have e : ∃ i ∈ G, f i x ≤ m := Classical.byContradiction fun q =>
      t ⟨x,hx,fun i hi => by have : ¬ f i x ≤ m := fun b => q ⟨i,hi,b⟩; omega⟩
    obtain ⟨i,hi,b⟩ := e
    have y := term_le_total (f := a x) (fun _ _ => by unfold a; split <;> decide) hi
    rwa [show a x i = 1 from if_pos b] at y
  have u := cube_mono h
  rw [cube_const,cube_total] at u
  have c := Rat.le_trans u (total_mono p)
  rw [total_const] at c; grind

end FJ.MaxDet
