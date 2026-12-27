import FJ.Combinatorics.MaximalDeterminants.ClassThree

/-! Sign matrices, row parity modulo four, and normalization in odd order. -/

namespace FJ.MaxDet

variable {α β : Type}

def Sign (x : Rat) := x = 1 ∨ x = -1
def Signs (A : Matrix α β) (I : List α) (J : List β) := ∀ i ∈ I, ∀ j ∈ J, Sign (A i j)

theorem Sign.square {x : Rat} (h : Sign x) : x*x = 1 := by unfold Sign at h; grind
theorem Sign.mul {x y : Rat} (h : Sign x) (g : Sign y) : Sign (x*y) := by
  unfold Sign at *; grind

theorem Sign.of_sq {x : Rat} (h : x*x = 1) : Sign x := by
  have p := Rat.mul_eq_zero.mp (show (x-1)*(x+1) = 0 by grind)
  unfold Sign; grind

theorem prod_sign {l : List α} {f : α → Rat} (h : ∀ i ∈ l, Sign (f i)) : Sign (prod l f) := by
  induction l with
  | nil => exact .inl rfl
  | cons i l ih => exact (h i (by simp)).mul (ih fun k hk => h k (by simp [hk]))

theorem prod_times (l : List α) (f g : α → Rat) :
    prod l (fun i => f i * g i) = prod l f * prod l g := by
  induction l <;> simp only [prod_nil, prod_cons, *] <;> grind

theorem Sign.odd_pow {x : Rat} (h : Sign x) {n : Nat} (o : n%2 = 1) : x^n = x := by
  have e (k : Nat) : x ^ (2*k+1) = x := by
    induction k with
    | zero => exact Rat.pow_one _
    | succ k ih =>
      rw [show 2*(k+1)+1 = 2*k+1+1+1 by omega,Rat.pow_succ,Rat.pow_succ,ih,h.square,Rat.one_mul]
  rw [show n = 2*(n/2)+1 by omega]
  exact e _

variable {I : List α} {J : List β} {A : Matrix α β}

theorem Signs.transposed (s : Signs A I J) : Signs (transpose A) J I :=
  fun j hj i hi => s i hi j hj

theorem Signs.diag (s : Signs A I J) {i : α} (hi : i ∈ I) :
    gram J A i i = (J.length : Rat) := by
  change total J (fun j => A i j * A i j) = _
  rw [total_congr (g := fun _ => 1) (fun j hj => (s i hi j hj).square), total_const,Rat.mul_one]

theorem hadamard_bound (s : Signs A I J) (d : J.Nodup) (len : I.length = J.length) :
    minor A I J * minor A I J ≤ (J.length : Rat)^I.length := by
  have h := hadamard d A I len
  rw [prod_congr (f := fun i => dot J (A i) (A i)) (g := fun _ => (J.length : Rat)) (fun _ hi => s.diag hi),prod_const] at h
  exact h

theorem dot_parity {f g : β → Rat} (p : ∀ j ∈ J, Sign (f j)) (q : ∀ j ∈ J, Sign (g j)) :
    ∃ z : Int, dot J f g = (J.length : Rat) - (1 - prod J f * prod J g) + 4*(z : Rat) := by
  induction J with
  | nil => exact ⟨0,by simp [dot]; grind⟩
  | cons j J ih =>
    have u : ∀ i ∈ J, Sign (f i) := fun i hi => p i (by simp [hi])
    have v : ∀ i ∈ J, Sign (g i) := fun i hi => q i (by simp [hi])
    obtain ⟨z,e⟩ := ih u v
    have a := (p j (by simp)).mul (q j (by simp))
    have b := (prod_sign u).mul (prod_sign v)
    have h : f j*prod J f*(g j*prod J g) = f j*g j*(prod J f*prod J g) := by grind
    simp only [dot,total_cons,prod_cons,List.length_cons,Rat.natCast_add,h] at e ⊢
    rw [e]
    rcases a with a|a
    · exact ⟨z,by rw [a]; grind⟩
    rcases b with b|b
    · exact ⟨z,by rw [a,b]; grind⟩
    exact ⟨z-1,by rw [a,b]; simp only [Rat.intCast_sub,Rat.intCast_one]; grind⟩

def rowSign (J : List β) (A : Matrix α β) (i : α) := prod J (A i)
def normalize (J : List β) (A : Matrix α β) : Matrix α β := fun i j => rowSign J A i * A i j

theorem Signs.row (h : Signs A I J) {i : α} (hi : i ∈ I) : Sign (rowSign J A i) :=
  prod_sign (h i hi)

theorem Signs.normalized (h : Signs A I J) : Signs (normalize J A) I J :=
  fun i hi j hj => (h.row hi).mul (h i hi j hj)

theorem Signs.row_normalized (h : Signs A I J) (o : J.length%2 = 1) {i : α} (hi : i ∈ I) :
    rowSign J (normalize J A) i = 1 := by
  change prod J (fun j => rowSign J A i * A i j) = 1
  rw [prod_times J (fun _ => rowSign J A i) (A i),prod_const,(h.row hi).odd_pow o]
  exact (h.row hi).square

theorem Signs.det_normalized (h : Signs A I J) :
    minor (normalize J A) I J * minor (normalize J A) I J = minor A I J * minor A I J := by
  have z := (prod_sign (l := I) (f := rowSign J A) (fun _ hi => h.row hi)).square
  unfold normalize
  rw [scale_rows]
  grind

theorem Signs.parity (h : Signs A I J) {i j : α} (hi : i ∈ I) (hj : j ∈ I)
    (e : rowSign J A i = rowSign J A j) :
    ∃ z : Int, gram J A i j = (J.length : Rat) + 4*(z : Rat) := by
  obtain ⟨z,t⟩ := dot_parity (h i hi) (h j hj)
  change gram J A i j = _ - (1 - rowSign J A i * rowSign J A j) + _ at t
  rw [e,(h.row hj).square] at t
  exact ⟨z,by grind⟩

/-- An odd order can be normalized simultaneously in both directions. -/
def normalizeBoth (I : List α) (J : List β) (A : Matrix α β) : Matrix α β :=
  fun i j => normalize J A i j * rowSign I (transpose A) j

theorem Signs.both (h : Signs A I J) : Signs (normalizeBoth I J A) I J :=
  fun i hi j hj => (h.normalized i hi j hj).mul (h.transposed.row hj)

theorem Signs.both_rows (h : Signs A I J) (o : J.length%2 = 1) {i : α} (hi : i ∈ I) :
    rowSign J (normalizeBoth I J A) i = prod J (rowSign I (transpose A)) := by
  change prod J (fun j => normalize J A i j * rowSign I (transpose A) j) = _
  rw [prod_times,show prod J (normalize J A i) = 1 from h.row_normalized o hi,Rat.one_mul]

theorem both_transpose (I : List α) (J : List β) (A : Matrix α β) :
    transpose (normalizeBoth I J A) = normalizeBoth J I (transpose A) := by
  funext j i
  simp only [normalizeBoth,normalize,transpose,show transpose (transpose A) = A from rfl]
  grind

end FJ.MaxDet
