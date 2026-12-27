import FJ.Combinatorics.MaximalDeterminants.AnchorDiameter

/-! Hamming balls in the independent variables, with a rational
exponential upper bound. -/

namespace FJ.MaxDet

def flips : Bits → Bits → Nat
  | a::x,b::y => (if a = b then 0 else 1)+flips x y
  | _,_ => 0

theorem flips_read {α : Type} [DecidableEq α] {I : List α} (d : I.Nodup)
    {x y : Bits} (a : x.length = I.length) (b : y.length = I.length) :
    dist I (readSign I x) (readSign I y) = (flips x y : Rat) := by
  induction I generalizing x y with
  | nil => simp only [List.length_nil,List.length_eq_zero_iff] at a b
           subst x y; simp [dist,flips]
  | cons i I ih =>
    cases x with
    | nil => simp at a
    | cons h x =>
      cases y with
      | nil => simp at b
      | cons t y =>
        obtain ⟨hi,v⟩ := List.nodup_cons.mp d
        have u := ih v (by simpa using a : x.length = I.length) (by simpa using b : y.length = I.length)
        have f : dist I (readSign (i::I) (h::x)) (readSign (i::I) (t::y)) =
            dist I (readSign I x) (readSign I y) := by
          apply total_congr
          intro j hj
          simp [readSign,show i ≠ j by grind]
        rw [dist,total_cons,flips,Rat.natCast_add]
        unfold dist at f u
        rw [f,u]
        cases h <;> cases t <;> simp [readSign,tick] <;> grind

theorem flips_moment (x : Bits) :
    cube x.length (fun y => (1/2 : Rat)^(flips x y)) = (3/4 : Rat)^x.length := by
  induction x with
  | nil => simp [cube,flips,Rat.pow_zero]
  | cons a x ih =>
    rw [List.length_cons,cube,Rat.pow_succ (3/4)]
    cases a <;> simp only [flips,Bool.false_eq_true,Bool.true_eq_false,↓reduceIte,Nat.zero_add,
      pow_sum,Rat.pow_one,bits_scaled,ih] <;> grind

theorem ball_moment (x y : Bits) (h : 8*(flips x y : Rat) ≤ x.length) :
    (9/10 : Rat)^x.length ≤ (1/2 : Rat)^(flips x y) := by
  have v : 8*flips x y ≤ x.length :=
    Rat.natCast_le_natCast.mp (by rw [Rat.natCast_mul,Rat.natCast_ofNat]; exact h)
  have f : (9/10 : Rat)^x.length ≤ (9/10 : Rat)^(8*flips x y) := by
    obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le v
    rw [e,pow_sum]
    have a := pow_base (show (0:Rat) ≤ 9/10 by grind) (show (9:Rat)/10 ≤ 1 by grind) k
    rw [show (1:Rat)^k = 1 by clear e a; induction k <;> simp [Rat.pow_zero,Rat.pow_succ, *]] at a
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left a (Rat.pow_nonneg (by grind))) (by
      rw [Rat.mul_one]; exact Rat.le_refl)
  rw [pow_times] at f
  exact Rat.le_trans f (pow_base (Rat.pow_nonneg (by grind)) (by decide +kernel) _)

theorem ball_mass {n : Nat} {p : Bits → Prop}
    (d : ∀ x : Bits, x.length = n → p x → ∀ y : Bits, y.length = n → p y →
      8*(flips x y : Rat) ≤ n) :
    cube n (fun x => tick (p x)) ≤ (5/6 : Rat)^n := by
  by_cases a : ∃ x : Bits, x.length = n ∧ p x
  · obtain ⟨x,rfl,h⟩ := a
    apply Rat.le_of_mul_le_mul_left _ (Rat.pow_pos (show (0:Rat) < 9/10 by grind) (n := x.length))
    rw [← bits_scaled,← power_product,show (9:Rat)/10*(5/6) = 3/4 by grind,← flips_moment]
    apply cube_mono
    intro y hy
    by_cases b : p y
    · rw [tick_yes b,Rat.mul_one]; exact ball_moment x y (d x rfl h y hy b)
    rw [tick_no b,Rat.mul_zero]; exact Rat.pow_nonneg (by grind)
  have f := cube_congr (n := n) (f := fun x => tick (p x)) (g := fun _ => 0)
    (fun x hx => tick_no (fun t => a ⟨x,hx,t⟩))
  rw [f,cube_const]; exact Rat.pow_nonneg (by grind)

end FJ.MaxDet
