import FJ.Combinatorics.HadamardOrders.Algebra

/-! A one-sided Gram identity for a square integer matrix implies its transpose
identity, including at norm zero. This removes a redundant input hypothesis. -/
namespace Skew
open Index
set_option linter.unusedSectionVars false
variable {α β : Type}

theorem sum_cons (a : α) (l : List α) (f : α → Int) :
    sum (a :: l) f = f a + sum l f := by simp [sum]

theorem sum_swap (l : List α) (r : List β) (f : α → β → Int) :
    sum l (fun i => sum r (f i)) = sum r (fun j => sum l (fun i => f i j)) := by
  induction l with
  | nil => induction r <;> simp [sum] at * <;> omega
  | cons a l ih => simp only [sum_cons, sum_add, ih]

theorem sum_scale_right (l : List α) (a : Int) (f : α → Int) :
    sum l (fun x => f x * a) = sum l f * a := by
  simp only [Int.mul_comm _ a, sum_scale]

theorem sum_pos (l : List α) (f : α → Int) (h : ∀ i, 0 ≤ f i) :
    0 ≤ sum l f ∧ (sum l f = 0 → ∀ i ∈ l, f i = 0) := by
  induction l with
  | nil => simp [sum]
  | cons a l ih =>
    rw [sum_cons]
    have := h a
    refine ⟨by omega, fun e i hi => ?_⟩
    rcases List.mem_cons.mp hi with rfl | m
    · omega
    · exact ih.2 (by omega) i m

variable [Index α] [DecidableEq α]

theorem assoc (X Y Z : Mat α) : (X * Y) * Z = X * (Y * Z) := by
  ext i j
  simp only [mul_at, ← sum_scale, ← sum_scale_right, Int.mul_assoc]
  exact sum_swap _ _ (fun k u => X i u * (Y u k * Z k j))

def trace (X : Mat α) := sum elems (fun i => X i i)

theorem trace_comm (X Y : Mat α) : trace (X * Y) = trace (Y * X) := by
  simp only [trace, mul_at, Int.mul_comm (Y _ _) (X _ _)]
  exact sum_swap _ _ (fun i j => X i j * Y j i)

theorem trace_add (X Y : Mat α) : trace (X + Y) = trace X + trace Y :=
  sum_add _ (fun i => X i i) (fun i => Y i i)

theorem trace_scale (a : Int) (X : Mat α) : trace (a •ₘ X) = a * trace X :=
  sum_scale _ a (fun i => X i i)

theorem trace_squares (X : Mat α) (h : trace (X * Xᵀ) = 0) : X = 0 := by
  have pos (i : α) := sum_pos elems (fun j => X i j * X i j) (fun j => by
    simpa [Int.pow_succ] using Int.sq_nonneg (X i j))
  have z := (sum_pos elems _ (fun i => (pos i).1)).2 h
  ext i j
  have e := (pos i).2 (z i (mem i)) j (mem j)
  exact (Int.mul_eq_zero.mp e).elim id id

theorem flip_gram {X : Mat α} {a : Int} (h : X * Xᵀ = a •ₘ 1) :
    Xᵀ * X = a •ₘ 1 := by
  let Q := Xᵀ * X + (-a) •ₘ 1
  have t : Qᵀ = Q := by
    have e : ((-a) •ₘ (1 : Mat α))ᵀ = (-a) •ₘ 1 := by ext; simp [eq_comm]
    simp only [Q,tr_add,tr_mul,tr_tr,e]
  have z : trace Q = 0 := by
    unfold Q
    rw [trace_add, trace_comm, h, trace_scale, trace_scale]
    grind
  have van : X * Q = 0 := by
    unfold Q
    rw [mul_add, ← assoc, h, scale_mul, mul_scale, one_mul, mul_one]
    ext; simp; grind
  have sq : Q * Qᵀ = (-a) •ₘ Q := by
    rw [t]
    change (Xᵀ * X + (-a) •ₘ 1) * Q = _
    rw [add_mul, assoc, van, mul_zero, scale_mul, one_mul]
    ext; simp
  have e : Q = 0 := trace_squares Q (by rw [sq, trace_scale, z, Int.mul_zero])
  ext i j
  have d := congrArg (fun U : Mat α => U i j) e
  simp only [Q,add_at,scale_at,zero_at] at d ⊢
  grind

end Skew
