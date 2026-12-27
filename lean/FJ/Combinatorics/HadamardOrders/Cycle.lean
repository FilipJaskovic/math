import FJ.Combinatorics.HadamardOrders.Matrix
namespace Skew
open Index

variable {v : Nat}
def delta (i j : Fin v) : Nat :=
  if i.val ≤ j.val then j.val - i.val else v + j.val - i.val

theorem delta_bounds (i j : Fin v) : delta i j < v ∧ (delta i j = 0 ↔ i = j) := by
  simp only [delta, Fin.ext_iff]; split <;> omega

theorem delta_flip (i j : Fin v) (h : i ≠ j) : delta i j + delta j i = v := by
  unfold delta; split <;> split <;> omega

theorem delta_add (i j t : Fin v) : i + t = j ↔ delta i j = t.val := by
  simp only [delta, Fin.ext_iff, Fin.add_def]
  by_cases h : i.val + t.val < v
  · rw [Nat.mod_eq_of_lt h]; split <;> omega
  · rw [Nat.mod_eq_sub_mod (by omega : i.val + t.val ≥ v), Nat.mod_eq_of_lt (by omega)]
    split <;> omega

theorem delta_neg (i j t : Fin v) : delta i j = (-t).val ↔ delta j i = t.val := by
  simp only [Fin.neg_def]
  have a := delta_bounds i j
  have b := delta_bounds j i
  by_cases h : t.val = 0
  · simp [h, a.2, b.2, eq_comm]
  · rw [Nat.mod_eq_of_lt (by omega)]
    by_cases e : i = j
    · omega
    · have := delta_flip i j e; omega

def shift (t : Fin v) : Mat (Fin v) :=
  ⟨fun i j => if i + t = j then 1 else 0⟩

theorem shift_at (i j t : Fin v) :
    shift t i j = if delta i j = t.val then 1 else 0 := by simp [shift, delta_add]

theorem shift_tr (t : Fin v) : (shift t)ᵀ = shift (-t) := by
  ext i j; simp [shift_at, delta_neg]

theorem shift_mul (s t : Fin v) : shift s * shift t = shift (s+t) := by
  ext i j
  simp [mul_at, shift, ite_mul, sum_delta elems nodup, mem]
  have e : i + s + t = i + (s+t) := by
    simp [Fin.add_def, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  rw [e]

theorem shift_comm (s t : Fin v) : shift s * shift t = shift t * shift s := by
  rw [shift_mul, shift_mul]
  simp [Fin.add_def, Nat.add_comm]

theorem shift_norm (t : Fin v) : shift t * shift (-t) = 1 := by
  rw [shift_mul]
  ext i j
  have e : (t + -t).val = 0 := by
    simp only [Fin.add_def, Fin.neg_def, Nat.add_mod_mod, Nat.add_sub_of_le (Nat.le_of_lt t.isLt), Nat.mod_self]
  simp [shift_at, e, (delta_bounds i j).2]

end Skew
