import FJ.Combinatorics.MaximalDeterminants.BinaryPlane

/-!
The binary fields of orders 2, 4, 8, 16, 32 suffice for repeated lifts.
The two constants for each field encode the logarithm and exponential
lists in little-endian digits in base q. Their correctness as field
tables is checked by reduction in the kernel.
-/

namespace FJ.MaxDet.BinaryField

def table {q : Nat} [NeZero q] (width log exp : Nat) (i j : Fin q) : Fin q :=
  if i.val = 0 ∨ j.val = 0 then ⟨0,Nat.pos_of_ne_zero (NeZero.ne _)⟩
  else
    let l := fun x => (log >>> (width*x)) % q
    Fin.ofNat q (exp >>> (width*((l i.val + l j.val) % (q-1))))

@[instance_reducible] def fieldOfTable {q : Nat} [NeZero q] (m : Fin q → Fin q → Fin q)
    (u : (0 : Fin q) ≠ 1)
    (a : ∀ i : Fin q, i ^^^ 0 = i)
    (b : ∀ i : Fin q, i ^^^ i = 0)
    (c : ∀ i j : Fin q, i ^^^ j = j ^^^ i)
    (d : ∀ i j k : Fin q, (i ^^^ j) ^^^ k = i ^^^ (j ^^^ k))
    (e : ∀ i, m i 1 = i) (f : ∀ i, m i 0 = 0) (g : ∀ i j, m i j = m j i)
    (h : ∀ i j k, m (m i j) k = m i (m j k))
    (l : ∀ i j k, m i (j ^^^ k) = m i j ^^^ m i k)
    (r : ∀ i j, m i j = 0 → i = 0 ∨ j = 0) : BinaryField (Fin q) :=
  { add := (· ^^^ ·), mul := m, zero := (0 : Fin q), ofNat := (1 : Fin q)
    elements := List.finRange q, nodup := List.nodup_finRange _, mem := List.mem_finRange
    distinct := u, add_zero := a, add_self := b, add_comm := c, add_assoc := d
    mul_one := e, mul_zero := f, mul_comm := g, mul_assoc := h, distrib := l, domain := r }

@[instance_reducible] def binary2 : BinaryField (Fin 2) := by
  apply fieldOfTable (table 1 0 1) <;> decide +kernel

@[instance_reducible] def binary4 : BinaryField (Fin 4) := by
  apply fieldOfTable (table 2 0x90 0x39) <;> decide +kernel

@[instance_reducible] def binary8 : BinaryField (Fin 8) := by
  apply fieldOfTable (table 3 0xb32640 0x17e711) <;> decide +kernel

set_option maxHeartbeats 1000000 in
@[instance_reducible] def binary16 : BinaryField (Fin 16) := by
  apply fieldOfTable (table 4 0xcbd679e3a5824100 0x9dfe7a5bc638421) <;> decide +kernel

set_option maxHeartbeats 6000000 in
@[instance_reducible] def binary32 : BinaryField (Fin 32) := by
  apply fieldOfTable (table 5 0x7e1cd82735d72c78f944bb114d9ba35cca290400
    0x49365df3e7d70c30e7bff78e3c74da28b041041) <;> decide +kernel

end FJ.MaxDet.BinaryField
