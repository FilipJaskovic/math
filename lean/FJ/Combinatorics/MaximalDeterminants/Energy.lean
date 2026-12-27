import FJ.Combinatorics.MaximalDeterminants.Reversal

/-! Euclidean inequalities written for squared norms and rectangular arrays. -/

namespace FJ.MaxDet

variable {α β : Type}

theorem sq_le {a b : Rat} (h : a*a ≤ b*b) (p : 0 ≤ b) : a ≤ b := by
  by_cases t : a ≤ b
  · exact t
  have r := Rat.mul_pos (show 0 < a-b by grind) (show 0 < a+b by grind)
  rw [show (a-b)*(a+b) = a*a-b*b by grind] at r
  grind

theorem dot_upper {a b : Rat} {I : List α} {x y : α → Rat}
    (p : 0 ≤ a) (q : 0 ≤ b) (u : dot I x x ≤ a*a) (v : dot I y y ≤ b*b) :
    dot I x y ≤ a*b := by
  apply sq_le _ (Rat.mul_nonneg p q)
  rw [show a*b*(a*b) = a*a*(b*b) by grind]
  exact Rat.le_trans (cauchy_dot I x y)
    (mul_mono (dot_nonneg _ _) (dot_nonneg _ _) u v)

theorem dot_lower {a b : Rat} {I : List α} {x y : α → Rat}
    (p : 0 ≤ a) (q : 0 ≤ b) (u : dot I x x ≤ a*a) (v : dot I y y ≤ b*b) :
    -(a*b) ≤ dot I x y := by
  have z : -dot I x y ≤ a*b := by
    apply sq_le _ (Rat.mul_nonneg p q)
    rw [show a*b*(a*b) = a*a*(b*b) by grind,
        show -dot I x y * -dot I x y = dot I x y*dot I x y by grind]
    exact Rat.le_trans (cauchy_dot I x y)
      (mul_mono (dot_nonneg _ _) (dot_nonneg _ _) u v)
  grind

theorem dot_twice (I : List α) (x y : α → Rat) :
    -(dot I x x + dot I y y) ≤ 2*dot I x y ∧
    2*dot I x y ≤ dot I x x + dot I y y := by
  have a := dot_nonneg I (fun i => x i + y i)
  have b := dot_nonneg I (fun i => x i - y i)
  rw [dot_add,dot_comm _ x,dot_comm _ y,dot_add,dot_add,dot_comm _ y x] at a
  rw [dot_sub,dot_comm _ x,dot_comm _ y,dot_sub,dot_sub,dot_comm _ y x] at b
  grind

def flat (A : Matrix α β) := fun x : α × β => A x.1 x.2
def innerM (I : List α) (J : List β) (A B : Matrix α β) := dot (pairs I J) (flat A) (flat B)

theorem inner_sum (I : List α) (J : List β) (A B : Matrix α β) :
    innerM I J A B = total I (fun i => dot J (A i) (B i)) := total_pairs I J _

theorem inner_self (I : List α) (J : List β) (A : Matrix α β) :
    innerM I J A A = energy I J A := inner_sum I J A A

theorem inner_comm (I : List α) (J : List β) (A B : Matrix α β) :
    innerM I J A B = innerM I J B A := dot_comm _ _ _

theorem inner_trace (I : List α) (J : List β) (A B : Matrix α β) :
    innerM I J A B = tr I (mm J A (transpose B)) := inner_sum I J A B

theorem energy_add (I : List α) (J : List β) (A B : Matrix α β) :
    energy I J (addM A B) = energy I J A + 2*innerM I J A B + energy I J B := by
  simp only [energy_sum,inner_sum,dot,addM,← mul_total,← total_add]
  apply total_congr
  intro _ _
  apply total_congr
  intro _ _
  grind

theorem energy_sub (I : List α) (J : List β) (A B : Matrix α β) :
    energy I J (subM A B) = energy I J A - 2*innerM I J A B + energy I J B := by
  simp only [energy_sum,inner_sum,dot,subM,← mul_total,← total_add,← total_sub]
  apply total_congr
  intro _ _
  apply total_congr
  intro _ _
  grind

theorem energy_twice (I : List α) (J : List β) (A B : Matrix α β) :
    energy I J (addM A B) ≤ 2*(energy I J A + energy I J B) ∧
    energy I J (subM A B) ≤ 2*(energy I J A + energy I J B) := by
  have t := dot_twice (pairs I J) (flat A) (flat B)
  change -(innerM I J A A + innerM I J B B) ≤ 2*innerM I J A B ∧
    2*innerM I J A B ≤ innerM I J A A + innerM I J B B at t
  rw [inner_self,inner_self] at t
  rw [energy_add,energy_sub]
  grind

theorem energy_triangle {I : List α} {J : List β} {A B : Matrix α β} {a b : Rat}
    (p : 0 ≤ a) (q : 0 ≤ b) (u : energy I J A ≤ a*a) (v : energy I J B ≤ b*b) :
    energy I J (addM A B) ≤ energy I J A + 2*(a*b) + energy I J B ∧
    energy I J (subM A B) ≤ energy I J A + 2*(a*b) + energy I J B := by
  rw [← inner_self] at u v
  have t : innerM I J A B ≤ a*b := dot_upper p q u v
  have s : -(a*b) ≤ innerM I J A B := dot_lower p q u v
  rw [energy_add,energy_sub]; grind

theorem energy_congr {I : List α} {J : List β} {A B : Matrix α β}
    (h : ∀ i ∈ I, ∀ j ∈ J, A i j = B i j) :
    energy I J A = energy I J B :=
  total_congr fun _ hi => dot_congr (h _ hi) (h _ hi)

theorem energy_pair (I : List α) (J : List β) (x : α → Rat) (y : β → Rat) (c : Rat) :
    energy I J (fun i j => c*x i*y j) = c*c*(dot I x x*dot J y y) := by
  simp only [energy_sum,dot,← total_mul,← mul_total]
  rw [total_comm I J (fun i j => c*x i*y j*(c*x i*y j))]
  apply total_congr
  intro _ _
  apply total_congr
  intro _ _
  grind

theorem energy_cons (I : List α) (i : α) (A : Matrix α α) :
    energy (i::I) (i::I) A = A i i*A i i + (dot I (A i) (A i) +
      dot I (transpose A i) (transpose A i)) + energy I I A := by
  simp only [energy_sum,total_cons,total_add,dot,transpose]
  grind

end FJ.MaxDet
