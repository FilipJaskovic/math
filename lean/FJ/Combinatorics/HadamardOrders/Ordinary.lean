import FJ.Combinatorics.HadamardOrders.Packet

namespace Skew
open Index
open scoped Classical

variable {α β : Type} {n b h : Nat}

theorem sum_pairs (l : List α) (r : List β) (f : α × β → Int) :
    sum (pairs l r) f = sum l (fun i => sum r (fun j => f (i,j))) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change sum (r.map (i, ·) ++ pairs l r) _ = _
    rw [sum_cons,← ih]
    simp [sum,Function.comp_def]

instance : Index Bool :=
  ⟨[false,true], by decide, fun b => by cases b <;> simp⟩

@[instance_reducible] private def singletonIx : Index Unit := ⟨[()], by simp, fun t => by cases t; simp⟩

@[instance_reducible] def bitsIndex : (n : Nat) → Index (Bits n)
  | 0 => singletonIx
  | n+1 =>
    letI := bitsIndex n
    inferInstanceAs (Index (Bool × Bits n))

private local instance (n : Nat) : Index (Bits n) := bitsIndex n

theorem bit_sum (n : Nat) (f : Bits n → Int) :
    sum elems f = isum n f := by
  induction n with
  | zero => exact Int.add_zero (f ())
  | succ n ih =>
    let g : Bool × Bits n → Int := f
    change sum (pairs [false,true] (elems (α:=Bits n))) g =
      isum n (fun t => g (false,t) + g (true,t))
    rw [sum_pairs,sum_cons,sum_cons,← ih,sum_add]
    simp [sum]

theorem bit_count (n : Nat) : size (Bits n) = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change size (Bool × Bits n) = _
    rw [size_prod,ih,Nat.pow_succ,Nat.mul_comm]
    rfl

/-- An ordinary real Hadamard matrix with the standard integer row products. -/
def Hadamard (N : Nat) :=
  ∃ A : Fin N → Fin N → Int, ∀ i j, Sign (A i j) ∧
    ((List.finRange N).map (fun k => A i k * A j k)).sum =
      (if i = j then (N:Int) else 0)

def flatten (W : Blocks n α) : Mat (Bits n × α) :=
  ⟨fun i j => W i.1 j.1 i.2 j.2⟩

theorem flatten_rows [Index α] [DecidableEq α] {W : Blocks n α}
    {a : Int} (e : Rows W a) :
    flatten W * (flatten W)ᵀ = a •ₘ 1 := by
  ext ⟨u,i⟩ ⟨v,j⟩
  rw [mul_at]
  change sum (pairs elems elems) (fun k => W u k.1 i k.2 * W v k.1 j k.2) = _
  rw [sum_pairs,bit_sum]
  change isum n (fun t => (W u t * (W v t)ᵀ) i j) = _
  rw [← bsum_at n (fun t => W u t * (W v t)ᵀ),e]
  split <;> simp [*]

theorem ordinary_of_rows [Index α] [DecidableEq α] (A : Mat α)
    (sg : ∀ i j, Sign (A i j)) (e : A * Aᵀ = (size α:Int) •ₘ 1) :
    Hadamard (size α) := by
  refine ⟨fun i j => A (label i) (label j), fun i j => ⟨sg _ _, ?_⟩⟩
  rw [dot,e]
  simp [label_inj]
  split <;> simp

theorem Packet.ordinary (P : Packet b h) : Hadamard (2^(b+1)*h) := by
  have n : size (Bits (b+1) × Fin h) = 2^(b+1)*h := by rw [size_prod,bit_count,size_fin]
  rw [← n]
  let e : h+0 ≤ h := Nat.le_refl h
  apply ordinary_of_rows (flatten (expand (P.eval e)))
  · intro ⟨i,x⟩ ⟨j,y⟩
    exact (P.support e i j x y).1 ⟨Nat.zero_le _, (delta_bounds x y).1⟩
  · rw [n]
    simpa using flatten_rows (P.rows_full e)

#print axioms Packet.ordinary
end Skew
