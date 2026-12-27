import FJ.Combinatorics.HadamardOrders.Tournament

/-! Evaluate coefficients in consecutive cyclic shifts. The row product of
two evaluations tests their Laurent correlation against one residue class. -/
namespace Skew
open Index
set_option linter.unusedSectionVars false
variable {v q h b : Nat} {α β : Type}

def isum : (n : Nat) → (Bits n → Int) → Int
  | 0, f => f ()
  | n+1, f => isum n (fun t => f (false,t) + f (true,t))

theorem bsum_at (n : Nat) (f : Bits n → Mat α) (x y : α) :
    bsum n f x y = isum n (fun t => f t x y) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [bsum,isum,ih,add_at]

theorem sum_single [DecidableEq α] (l : List α) (nd : l.Nodup) (x : α)
    (m : x ∈ l) (f : α → Int) (z : ∀ i, i ≠ x → f i = 0) : sum l f = f x := by
  have g : (fun i => if x = i then f i else 0) = f := by
    funext i; split <;> grind
  have e := sum_delta l nd x f
  rwa [g,if_pos m] at e

theorem sum_vanish (l : List α) (f : α → Int) (z : ∀ i, f i = 0) : sum l f = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [sum_cons,z,ih,Int.zero_add]

def slot (e : h+q ≤ v) (i : Fin h) : Fin v := ⟨i.val+q, by omega⟩

def cyclic (e : h+q ≤ v) (f : Fin h → Int) : Mat (Fin v) :=
  ⟨fun x y => sum elems (fun i => f i * shift (slot e i) x y)⟩

theorem cyclic_in (e : h+q ≤ v) (f : Fin h → Int) (x y : Fin v) (i : Fin h)
    (d : delta x y = i.val+q) : cyclic e f x y = f i := by
  simp only [cyclic]
  rw [sum_single elems nodup i (mem i)]
  · simp [shift_at,slot,d]
  · intro j ne
    have nd : delta x y ≠ j.val+q := by omega
    simp [shift_at,slot,nd]

theorem cyclic_out (e : h+q ≤ v) (f : Fin h → Int) (x y : Fin v)
    (d : ¬(q ≤ delta x y ∧ delta x y < h+q)) : cyclic e f x y = 0 := by
  apply sum_vanish
  intro i
  have nd : delta x y ≠ i.val+q := by omega
  simp [shift_at,slot,nd]

def residue (x y : Fin v) (d : Int) : Int :=
  if delta x y = ((v:Int)-d).toNat % v then 1 else 0

theorem residue_zero (x y : Fin v) :
    residue x y 0 = if x = y then 1 else 0 := by
  simp [residue, (delta_bounds x y).2]

theorem slot_mul (e : h+q ≤ v) (i j : Fin h) (x y : Fin v) :
    (shift (slot e i) * (shift (slot e j))ᵀ) x y =
      residue x y ((j.val:Int)-i.val) := by
  rw [shift_tr,shift_mul,shift_at]
  simp only [slot,Fin.add_def,Fin.neg_def,Nat.add_mod_mod,residue]
  have s : i.val + q + (v - (j.val + q)) = ((v:Int)-(j.val-i.val)).toNat := by omega
  rw [s]

theorem sum_dot (l : List α) (r : List β) (f : α → Int) (g : β → Int) :
    sum l f * sum r g = sum l (fun i => sum r (fun j => f i * g j)) := by
  simp only [sum_scale, sum_scale_right]

theorem sum_triple {γ : Type} (l : List α) (r : List β) (t : List γ)
    (f : α → β → γ → Int) :
    sum l (fun i => sum r (fun j => sum t (f i j))) =
    sum r (fun j => sum t (fun k => sum l (fun i => f i j k))) := by
  rw [sum_swap l r (fun i j => sum t (f i j))]
  exact congrArg (sum r) (funext fun j => sum_swap l t (fun i k => f i j k))

def correlation (f g : Fin h → Int) (φ : Int → Int) :=
  sum elems (fun i => sum elems (fun j => f i * g j * φ ((j.val:Int)-i.val)))

theorem cyclic_mul (e : h+q ≤ v) (f g : Fin h → Int) (x y : Fin v) :
    (cyclic e f * (cyclic e g)ᵀ) x y = correlation f g (residue x y) := by
  simp only [mul_at,tr_at,cyclic,correlation]
  simp only [sum_dot]
  rw [sum_triple]
  apply congrArg (sum _)
  funext i
  apply congrArg (sum _)
  funext j
  rw [← slot_mul e i j x y,mul_at,← sum_scale]
  apply congrArg (sum _)
  funext t
  simp only [tr_at]
  grind

end Skew
