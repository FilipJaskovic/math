import FJ.Combinatorics.PartialHadamards.ProductBound

/-!
# Maximum deficit and indicators

The largest deficit at modulus `m` occurs precisely when an indicator
of `m` coordinates belongs to the code. A sign pairing to a multiple
of `m` with that indicator must be constant on the indicated positions.
-/

namespace FJ.Combinatorics.PartialHadamards
open FJ.Lattices.LongShadows

variable {m n : Nat} {E : ModCode m n} {a x y : IntVec n}

/-- Indicator of a set of coordinates. -/
def IsIndicator (a : IntVec n) : Prop := ∀ i, a i = 0 ∨ a i = 1

theorem IsIndicator.dot_self (ha : IsIndicator a) : dotI a a = sumFinInt a := by
  apply sumFinInt_congr
  intro i
  rcases ha i with h | h <;> simp [h]

private theorem sum_bound_eq {x y : IntVec n} (h : ∀ i, x i ≤ y i) :
    sumFinInt x ≤ sumFinInt y ∧ (sumFinInt x = sumFinInt y → x = y) := by
  induction n with
  | zero => exact ⟨Int.le_refl _, fun _ => funext fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨hle, he⟩ := ih (x := fun i => x i.succ) (y := fun i => y i.succ) (fun i => h i.succ)
    have h0 := h 0
    rw [sumFinInt_succ x, sumFinInt_succ y]
    refine ⟨by omega, fun hsum => funext fun i => ?_⟩
    exact Fin.cases (by omega) (fun j => congrFun (he (by omega)) j) i

theorem isIndicator_of_eq (h : dotI a a = sumFinInt a) : IsIndicator a := by
  have he : a = fun i => a i * a i := by
    refine (sum_bound_eq ?_).2 h.symm
    intro i
    by_cases h : 0 < a i
    · have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ a i by omega) (show 0 ≤ a i by omega)
      rwa [Int.mul_one] at this
    · have := int_sq_nonneg (a i); omega
  intro i
  have hi : a i = a i * a i := congrFun he i
  have hz : a i * (a i - 1) = 0 := by rw [Int.mul_sub, Int.mul_one, ← hi]; omega
  have := Int.mul_eq_zero.mp hz
  omega

theorem IsSign.sum_bound (hx : IsSign x) :
    sumFinInt x ≤ n ∧ (sumFinInt x = n → x = ones n) := by
  rw [← sum_ones n]
  exact sum_bound_eq (fun i => by have := hx i; unfold ones; omega)

theorem IsIndicator.dot_bound (ha : IsIndicator a) (hx : IsSign x) :
    dotI x a ≤ sumFinInt a ∧
      (dotI x a = sumFinInt a → ∀ i, a i = 1 → x i = 1) := by
  have h : ∀ i, x i * a i ≤ a i := by
    intro i
    rcases ha i with e | e <;> rcases hx i with f | f <;> simp [e, f]
  obtain ⟨hle, he⟩ := sum_bound_eq (x := fun i => x i * a i) h
  refine ⟨hle, fun hdot i hi => ?_⟩
  have h' : x i * a i = a i := congrFun (he hdot) i
  rwa [hi, Int.mul_one] at h'

/-- The sum of an odd number of signs is a multiple of that number
only in the two constant cases. -/
theorem IsIndicator.constant_on (ha : IsIndicator a) (hm : m%2=1)
    (hs : sumFinInt a = m) (hx : IsSign x) (hdiv : (m : Int) ∣ dotI x a) :
    ∃ c : Int, (c = 1 ∨ c = -1) ∧ ∀ i, a i = 1 → x i = c := by
  obtain ⟨k, hk⟩ := hdiv
  obtain ⟨hp, hep⟩ := ha.dot_bound hx
  obtain ⟨hn, hen⟩ := ha.dot_bound hx.neg
  have hodd := hx.dot_mod_two a
  rw [hk, hs, Int.mul_emod, show (m : Int)%2 = 1 by omega, Int.one_mul, Int.emod_emod] at hodd
  rw [hk, hs] at hp
  rw [dotI_neg_left, hk, hs, ← Int.mul_neg] at hn
  have := Int.le_of_mul_le_mul_left (show (m : Int) * k ≤ m * 1 by omega) (by omega)
  have := Int.le_of_mul_le_mul_left (show (m : Int) * (-k) ≤ m * 1 by omega) (by omega)
  rcases show k = 1 ∨ k = -1 by omega with rfl | rfl
  · exact ⟨1, Or.inl rfl, hep (by rw [hk, Int.mul_one, hs])⟩
  · refine ⟨-1, Or.inr rfl, fun i hi => ?_⟩
    have := hen (by rw [dotI_neg_left, hk, hs]; simp) i hi
    unfold negInt at this
    omega

/-- Turn an indicator into the sign positive precisely on its support. -/
def indicatorSign (a : IntVec n) := subInt (smulInt 2 a) (ones n)

theorem IsIndicator.sign (ha : IsIndicator a) : IsSign (indicatorSign a) := by
  intro i
  have := ha i
  unfold indicatorSign subInt smulInt ones
  omega

theorem indicatorSign_sum (a : IntVec n) :
    sumFinInt (indicatorSign a) = 2 * sumFinInt a - n := by
  unfold indicatorSign subInt smulInt
  rw [sumFinInt_sub, sumFinInt_mul_left, sum_ones]

theorem IsSign.exists_indicator (hx : IsSign x) :
    ∃ a : IntVec n, IsIndicator a ∧ x = indicatorSign a := by
  refine ⟨fun i => (x i + 1)/2, fun i => by have := hx i; dsimp; omega, ?_⟩
  funext i
  have := hx i
  simp only [indicatorSign, subInt, smulInt, ones]
  omega

theorem ModCode.IsCode.indicatorSign_mem (hE : E.IsCode) (ha : a ∈ E) :
    indicatorSign a ∈ E := E.sub_mem (E.smul_mem 2 ha) hE.ones_mem

theorem ModCode.IsCode.mem_of_indicatorSign (hE : E.IsCode) (hodd : m%2=1)
    (ha : indicatorSign a ∈ E) : a ∈ E := by
  apply E.cancel_two hodd
  have h := E.add_mem ha hE.ones_mem
  rwa [show addInt (indicatorSign a) (ones n) = smulInt 2 a by
    funext i; simp [addInt, indicatorSign, subInt]] at h

namespace ModCode.IsCode

theorem deficit_le (hE : E.IsCode) (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2=1) :
    2*E.d + 1 ≤ m := by
  have ht : 0 < E.t := List.length_pos_iff.mpr (List.ne_nil_of_mem hE.ones_mem_rows)
  have := hE.t_add_r hn hm hodd
  have := hE.lower_row_bound hn hm hodd
  omega

theorem modulus_le_mu (hE : E.IsCode) (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2=1) :
    m ≤ E.mu := by
  have := hE.deficit_le hn hm hodd
  have h := Int.mul_le_mul_of_nonneg_left (show 4 ≤ (n : Int) - 8*E.d by omega)
    (show (0 : Int) ≤ m by omega)
  rw [← hE.scaled_mu_eq hn hm hodd, Int.mul_comm] at h
  omega

theorem max_deficit_iff (hE : E.IsCode) (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2=1) :
    2*E.d + 1 = m ↔ E.mu = m := by
  have he := hE.scaled_mu_eq hn hm hodd
  constructor
  · intro h
    rw [show (n : Int) - 8*E.d = 4 by omega, Int.mul_comm] at he
    omega
  · intro h
    rw [h, Int.mul_comm] at he
    have := Int.eq_of_mul_eq_mul_left (show (m : Int) ≠ 0 by omega) he
    omega

/-- At the maximum deficit all odd minimizers are signed indicators. -/
theorem indicator_of_min (hE : E.IsCode) (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2=1)
    (ha : E.IsOddLift a) (hsq : dotI a a = m) :
    (IsIndicator a ∧ sumFinInt a = m) ∨ (IsIndicator (negInt a) ∧ sumFinInt (negInt a) = m) := by
  have hmin : ∀ b, E.IsOddLift b → dotI a a ≤ dotI b b := by
    intro b hb
    have := hE.modulus_le_mu hn hm hodd
    have := (E.mu_spec hn hm hodd).2 b hb
    omega
  have hpair := ha.shortest_pairing hn (by omega) hE.isIsotropic hmin
    (show IsSign (ones n) from fun _ => Or.inl rfl) hE.ones_mem
  rw [dotI_ones_left] at hpair
  rcases hpair with hs | hs
  · exact Or.inl ⟨isIndicator_of_eq (hsq.trans hs.symm), hs⟩
  · have hs' : sumFinInt (negInt a) = m := by unfold negInt; rw [sumFinInt_neg, hs]; simp
    exact Or.inr ⟨isIndicator_of_eq (by rw [dotI_neg_left, dotI_neg_right, hsq, hs']; simp), hs'⟩

theorem mu_eq_iff_indicator (hE : E.IsCode) (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2=1) :
    E.mu = m ↔ ∃ a ∈ E, IsIndicator a ∧ sumFinInt a = m := by
  constructor
  · intro h
    obtain ⟨a, ha, hsq⟩ := (E.mu_spec hn hm hodd).1
    rw [h] at hsq
    rcases hE.indicator_of_min hn hm hodd ha hsq with h' | h'
    · exact ⟨a, ha.1, h'⟩
    · exact ⟨negInt a, E.neg_mem ha.1, h'⟩
  · rintro ⟨a, ha, hi, hs⟩
    have := (E.mu_spec hn hm hodd).2 a ⟨ha, by omega⟩
    rw [hi.dot_self, hs] at this
    have := hE.modulus_le_mu hn hm hodd
    omega

/-- At maximum deficit, one, two or four lines are the only possibilities. -/
theorem t_at_max_deficit (hE : E.IsCode) (hn : n = 4*m) (hm : 3 ≤ m)
    (hodd : m%2=1) (hmax : 2*E.d + 1 = m) : E.t = 1 ∨ E.t = 2 ∨ E.t = 4 := by
  have ht : 0 < E.t := List.length_pos_iff.mpr (List.ne_nil_of_mem hE.ones_mem_rows)
  have := hE.t_add_r hn hm hodd
  have := hE.lower_row_bound hn hm hodd
  have := hE.ne_lower_add_one hn hm hodd
  omega

end ModCode.IsCode
end FJ.Combinatorics.PartialHadamards
