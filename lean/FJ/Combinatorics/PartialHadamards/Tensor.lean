import FJ.Combinatorics.PartialHadamards.TensorSpace

/-!
# Small budgets in the tensor count

The estimates below isolate the numerical steps of §13. The local
bound levels off at twenty-three. For a numerical index budget, the
extra factor of nine saves two powers of seven.
-/

namespace FJ.Combinatorics.PartialHadamards.Tensor

open ModCode

def localBound (r : Nat) : Nat := if r = 1 then 3 else if r = 2 then 9 else 23

/-- The three largest ranks control the first-point count for ν = 3, 4. -/
theorem first_estimate {ν B a b c : Nat} (hν : 3 ≤ ν) (hν' : ν ≤ 4)
    (hB : B ≤ 6) (hc : 1 ≤ c) (hab : b ≤ a) (hbc : c ≤ b)
    (hr : a+b+c+ν ≤ B+3) :
    localBound a + localBound b + (2^(ν-1)-2)*localBound c ≤ gain28 B := by
  apply Nat.le_trans _ (gain28_law.mono (show a+b+c+ν-3 ≤ B by omega))
  have table : ∀ i : Fin 2, ∀ x : Fin 5, ∀ y z : Fin 3,
      1 ≤ z.val → z.val ≤ y.val → y.val ≤ x.val → x.val+y.val+z.val+i.val ≤ 6 →
      localBound x + localBound y + (2^(i.val+3-1)-2)*localBound z ≤
        gain28 (x.val+y.val+z.val+(i.val+3)-3) := by decide
  obtain ⟨i, hi⟩ : ∃ i, ν = i + 3 := ⟨ν - 3, by omega⟩
  subst ν
  exact table ⟨i, by omega⟩ ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨c, by omega⟩ hc hbc hab (by
    change a+b+c+i ≤ 6
    omega)

/-- The count by local projective points when at most one extra
tensor is needed beyond a basis of the first factor. -/
theorem second_estimate {ν B : Nat} (hν : 5 ≤ ν) (hn : ν ≤ B) (hB : B ≤ 6) :
    3 * (ν + if ν = B then 0 else 7) ≤ gain28 B := by
  rcases (show ν = 5 ∨ ν = 6 by omega) with rfl | rfl <;>
    rcases (show B = 5 ∨ B = 6 by omega) with rfl | rfl <;> first | decide | omega

/-- The numerical branch of the index estimate works for any index
and does not require an assumption on its prime factors. -/
theorem numerical_index {I j : Nat} (hi : 0 < I) (hj : j ≤ 8) (hb : I ≤ 7^j) :
    ¬63 ∣ I ∨ ∃ v, v ≤ 6 ∧ v ≤ j ∧ ¬7^(v+1) ∣ I := by
  by_cases h : 63 ∣ I
  · have h9 : 9 ∣ I := Nat.dvd_trans (by decide : 9 ∣ 63) h
    refine Or.inr ⟨j-2, by omega, by omega, fun hv => ?_⟩
    have hc := (by decide : Nat.Coprime 9 7).pow_right (j-2+1)
    have hle := Nat.le_of_dvd hi (hc.mul_dvd_of_dvd_of_dvd h9 hv)
    have he := Nat.pow_le_pow_right (by decide : 0 < 7)
      (show j ≤ j-2+1+1 by omega)
    rw [Nat.pow_succ] at he
    omega
  · exact Or.inl h

end FJ.Combinatorics.PartialHadamards.Tensor
