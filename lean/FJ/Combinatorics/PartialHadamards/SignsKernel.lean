import FJ.Combinatorics.PartialHadamards.SignsRows

/-!
# Duality and characteristic minima in integer coordinates

The descriptions below are intrinsic to the displayed subgroups, so they
can also be applied before choosing bases in an orthogonal sum. In the
reverse minimum estimate it suffices to reflect the all-ones component
of an arbitrary characteristic. Its coefficient is odd, even when the
characteristic is not shortest.
-/

namespace FJ.Combinatorics.PartialHadamards

open FJ.Lattices.LongShadows

variable {m n : Nat} {E : ModCode m n} {x y w : IntVec n}

/-- Characteristic condition in coordinates where the pairing is `x·y/n`. -/
def ScaledChar (P : IntVec n → Prop) (w : IntVec n) : Prop :=
  P w ∧ ∀ x, P x → (2*n : Int) ∣ dotI w x - dotI x x

private theorem scaled_parity {a b : Int} (hn : 0 < n) :
    (2*n : Int) ∣ (n : Int)*a - (n : Int)*b ↔ a%2 = b%2 := by
  constructor
  · rintro ⟨k, hk⟩
    have h : a-b = 2*k := by
      apply Int.eq_of_mul_eq_mul_left (show (n : Int) ≠ 0 by omega)
      rw [Int.mul_sub, hk]
      grind
    omega
  · intro h
    obtain ⟨k, hk⟩ := Int.dvd_iff_emod_eq_zero.mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h)
    exact ⟨k, by rw [← Int.mul_sub, hk]; grind⟩

namespace ModCode.IsCode

theorem split_L (hE : E.IsCode) (hx : E.L x) :
    ∃ c : Int, ∃ y, E.K y ∧ x = addInt (smulInt c (ones n)) y := by
  obtain ⟨c, hc⟩ := hx.2.1
  let y := subInt x (smulInt c (ones n))
  refine ⟨c, y, K_iff.mpr ⟨E.L_subgroup.sub_mem hx (E.L_subgroup.smul_mem c hE.ones_mem_L), ?_⟩, ?_⟩
  · unfold y subInt smulInt
    rw [sumFinInt_sub, sumFinInt_mul_left, hc, sum_ones, Int.mul_comm]
    omega
  · funext i
    simp only [y, addInt, subInt]
    omega

theorem L_iff_sum (hE : E.IsCode) :
    E.L x ↔ ∃ c : Int, ∃ y, E.K y ∧ x = addInt (smulInt c (ones n)) y := by
  refine ⟨hE.split_L, ?_⟩
  rintro ⟨c, y, hy, rfl⟩
  exact E.L_subgroup.add_mem (E.L_subgroup.smul_mem c hE.ones_mem_L) (K_iff.mp hy).1

theorem L_dual (hE : E.IsCode) (hn : n = 4*m) (hm : 3 ≤ m)
    {q : Int} (hq : q ≠ 0) {x : IntVec n}
    (hp : ∀ y, E.L y → (q*n : Int) ∣ dotI x y) :
    ∃ z, E.L z ∧ x = smulInt q z := by
  let z : IntVec n := fun i => x i / q
  have he : x = smulInt q z := by
    funext i
    apply Eq.symm
    apply Int.mul_ediv_cancel'
    obtain ⟨k, hk⟩ := hp _ (E.multiple_mem_L hn (unitInt i))
    rw [dotI_smul_right, dotI_unit_right] at hk
    refine ⟨k, ?_⟩
    apply Int.eq_of_mul_eq_mul_left (show (n : Int) ≠ 0 by omega)
    rw [hk]
    grind
  refine ⟨z, hE.mem_L_of_pairings hn hm ?_, he⟩
  intro y hy
  obtain ⟨k, hk⟩ := hp y hy
  rw [he, dotI_smul_left, Int.mul_assoc] at hk
  exact ⟨k, Int.eq_of_mul_eq_mul_left hq hk⟩

/-- Duality on the sum-zero hyperplane, with a common denominator `q`. -/
theorem K_dual (hE : E.IsCode) (hn : n = 4*m) (hm : 3 ≤ m) (_hodd : m%2 = 1)
    {q : Int} (hq : q ≠ 0) {x : IntVec n} (hs : sumFinInt x = 0)
    (hp : ∀ y, E.K y → (q*n : Int) ∣ dotI x y) :
    ∃ z, E.K z ∧ x = smulInt q z := by
  have hL : ∀ y, E.L y → (q*n : Int) ∣ dotI x y := by
    intro y hy
    obtain ⟨c, a, ha, rfl⟩ := hE.split_L hy
    rw [dotI_add_right, dotI_smul_right, dotI_ones_right, hs, Int.mul_zero, Int.zero_add]
    exact hp a ha
  obtain ⟨z, hz, he⟩ := hE.L_dual hn hm hq hL
  rw [he] at hs
  unfold smulInt at hs
  rw [sumFinInt_mul_left] at hs
  exact ⟨z, K_iff.mpr ⟨hz, (Int.mul_eq_zero.mp hs).resolve_left hq⟩, he⟩

theorem K_unit_iff (hE : E.IsCode) (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2 = 1)
    {x : IntVec n} (hx : E.K x) : dotI x x = n ↔ IsSign x := by
  refine ⟨fun h => isSign_of_odd_of_dot_self ?_ h, IsSign.dot_self⟩
  intro i
  exact (hE.norm_parity hn hm hodd (K_iff.mp hx).1
    (t := 1) (by rw [h, Int.mul_one]) i).symm

theorem axis_scaledChar (hE : E.IsCode) (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2 = 1)
    (i : Fin n) : ScaledChar E.L (smulInt (n : Int) (unitInt i)) := by
  refine ⟨E.multiple_mem_L hn _, fun y hy => ?_⟩
  obtain ⟨t, ht⟩ := hE.L_integral hn hm hodd hy hy
  rw [dotI_smul_left, dotI_unit_left, ht, scaled_parity (by omega)]
  exact (hE.norm_parity hn hm hodd hy ht i).symm

theorem oddLift_scaledChar (hE : E.IsCode) (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2 = 1)
    {a : IntVec n} (ha : E.IsOddLift a) : ScaledChar E.L (smulInt 4 a) := by
  refine ⟨hE.four_mem_L hn ha.1, fun y hy => ?_⟩
  obtain ⟨t, ht⟩ := hE.L_integral hn hm hodd hy hy
  obtain ⟨k, hk⟩ := hE.orth ha.1 hy.1
  let i : Fin n := ⟨0, by omega⟩
  have hp := hy.2.2.dot_mod_two a i
  rw [dotI_comm, hk, odd_mul_mod_two (by omega), Int.mul_comm (y i), odd_mul_mod_two ha.2] at hp
  have hd : dotI (smulInt 4 a) y = n*k := by
    rw [dotI_smul_left, hk, ← Int.mul_assoc, show (n : Int) = 4*m by omega]
  rw [hd, ht, scaled_parity (by omega)]
  exact hp.trans (hE.norm_parity hn hm hodd hy ht i).symm

/-- A characteristic has an odd mean, since the all-ones vector is a unit. -/
theorem char_mean (hE : E.IsCode) (hn : 0 < n) (hw : ScaledChar E.L w) :
    ∃ c : Int, sumFinInt w = n*c ∧ c%2 = 1 := by
  obtain ⟨c, hc⟩ := hw.1.2.1
  have h := hw.2 _ hE.ones_mem_L
  rw [dotI_ones_right, dotI_ones_left, sum_ones, hc] at h
  exact ⟨c, hc, (scaled_parity (a := c) (b := 1) hn).mp (by rwa [Int.mul_one])⟩

/-- The `n eᵢ` characteristic and an arbitrary characteristic differ by
twice a lattice vector. In particular all entries agree modulo four. -/
theorem char_coset (hE : E.IsCode) (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2 = 1)
    (hw : ScaledChar E.L w) (i : Fin n) :
    ∃ z, E.L z ∧ subInt w (smulInt (n : Int) (unitInt i)) = smulInt 2 z := by
  apply hE.L_dual hn hm (by decide)
  intro x hx
  have h := Int.dvd_sub (hw.2 x hx) ((hE.axis_scaledChar hn hm hodd i).2 x hx)
  rw [dotI_sub_left]
  have hs (a b c : Int) : a - b - (c - b) = a - c := by omega
  rwa [hs] at h

/-- The reflection in the all-ones direction preserves length and moves the
second possible residue class of coordinates to zero modulo four. -/
theorem char_four (hE : E.IsCode) (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2 = 1)
    (hw : ScaledChar E.L w) :
    ∃ v, E.L v ∧ (∀ j, v j%4 = 0) ∧ dotI v v = dotI w w ∧
      ∃ c : Int, sumFinInt v = n*c ∧ c%2 = 1 := by
  let i : Fin n := ⟨0, by omega⟩
  obtain ⟨z, hz, hwz⟩ := hE.char_coset hn hm hodd hw i
  obtain ⟨c, hc, hco⟩ := hE.char_mean (by omega) hw
  have hp (j : Fin n) : w j%4 = (2*z i)%4 := by
    have h := congrFun hwz j
    have hpar := hz.2.2 j i
    simp only [subInt, smulInt, show (n : Int) = 4*m by omega, Int.mul_assoc] at h
    omega
  by_cases h : z i%2 = 0
  · exact ⟨w, hw.1, fun j => by rw [hp]; omega, rfl, c, hc, hco⟩
  let v := subInt w (smulInt (2*c) (ones n))
  refine ⟨v, E.L_subgroup.sub_mem hw.1 (E.L_subgroup.smul_mem _ hE.ones_mem_L), ?_, ?_, -c, ?_, by omega⟩
  · intro j
    have := hp j
    simp only [v, subInt, smulInt, ones, Int.mul_one]
    omega
  · unfold v
    rw [dotI_sub_left, dotI_sub_right, dotI_sub_right,
      dotI_smul_right, dotI_smul_left, dotI_smul_left, dotI_smul_right,
      dotI_ones_left, dotI_ones_left, dotI_ones_right, sum_ones, hc]
    grind
  · unfold v subInt smulInt
    rw [sumFinInt_sub, sumFinInt_mul_left, sum_ones, hc]
    grind

theorem char_oddLift (hE : E.IsCode) (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2 = 1)
    (hw : ScaledChar E.L w) : ∃ a, E.IsOddLift a ∧ dotI w w = 16 * dotI a a := by
  obtain ⟨v, hv, hp, hsq, c, hc, hco⟩ := hE.char_four hn hm hodd hw
  let a : IntVec n := fun j => v j / 4
  have hva : v = smulInt 4 a := by
    funext j
    have := hp j
    change v j = 4 * (v j / 4)
    omega
  refine ⟨a, ⟨?_, ?_⟩, ?_⟩
  · apply E.cancel_two hodd
    apply E.cancel_two hodd
    rw [show smulInt 2 (smulInt 2 a) = v by
      rw [hva]
      funext i; simp only [smulInt]; omega]
    exact hv.1
  · rw [hva] at hc
    unfold smulInt at hc
    rw [sumFinInt_mul_left, show (n : Int) = 4*m by omega, Int.mul_assoc] at hc
    rw [Int.eq_of_mul_eq_mul_left (by decide : (4 : Int) ≠ 0) hc, odd_mul_mod_two (by omega), hco]
  · rw [← hsq, hva, dotI_smul_left, dotI_smul_right]
    omega

theorem min_identity (hE : E.IsCode) (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2 = 1) :
    (n : Int)*(n - 8*E.d) = 16*(E.mu : Int) := by
  have h := congrArg (fun t : Nat => (t : Int)) (hE.mu_add hn hm hodd)
  simp only [Int.natCast_add, Int.natCast_mul] at h
  rw [show (n : Int) = 4*m by omega]
  grind

/-- Least ordinary squared length of a characteristic in the full model. -/
theorem L_min (hE : E.IsCode) (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2 = 1) :
    (∃ w, ScaledChar E.L w ∧ dotI w w = (n : Int)*(n - 8*E.d)) ∧
      ∀ w, ScaledChar E.L w → (n : Int)*(n - 8*E.d) ≤ dotI w w := by
  obtain ⟨⟨a, ha, he⟩, hmin⟩ := E.mu_spec hn hm hodd
  rw [hE.min_identity hn hm hodd]
  constructor
  · refine ⟨_, hE.oddLift_scaledChar hn hm hodd ha, ?_⟩
    rw [dotI_smul_left, dotI_smul_right, he]
    omega
  · intro w hw
    obtain ⟨b, hb, hsq⟩ := hE.char_oddLift hn hm hodd hw
    have := hmin b hb
    omega

theorem K_to_L_char (hE : E.IsCode) (hw : ScaledChar E.K w) :
    ScaledChar E.L (addInt (ones n) w) := by
  refine ⟨E.L_subgroup.add_mem hE.ones_mem_L (K_iff.mp hw.1).1, fun x hx => ?_⟩
  obtain ⟨c, y, hy, rfl⟩ := hE.split_L hx
  obtain ⟨k, hk⟩ := hw.2 _ hy
  have hc : (c - c*c)%2 = 0 := by
    rw [Int.sub_emod, Int.mul_emod]
    rcases show c%2 = 0 ∨ c%2 = 1 by omega with h | h <;> rw [h] <;> decide
  obtain ⟨l, hl⟩ := Int.dvd_iff_emod_eq_zero.mpr hc
  refine ⟨l + k, ?_⟩
  simp only [dotI_add_left, dotI_add_right, dotI_smul_left, dotI_smul_right]
  simp only [dotI_ones_left, dotI_ones_right, hy.2.1, hw.1.2.1, sum_ones]
  grind

theorem L_to_K_char (hE : E.IsCode) (hw : ScaledChar E.L w)
    {c : Int} (hc : sumFinInt w = n*c) :
    ScaledChar E.K (subInt w (smulInt c (ones n))) := by
  constructor
  · refine K_iff.mpr ⟨E.L_subgroup.sub_mem hw.1 (E.L_subgroup.smul_mem c hE.ones_mem_L), ?_⟩
    unfold subInt smulInt
    rw [sumFinInt_sub, sumFinInt_mul_left, hc, sum_ones, Int.mul_comm]
    omega
  · intro x hx
    rw [dotI_sub_left, dotI_smul_left, dotI_ones_left, hx.2.1, Int.mul_zero, Int.sub_zero]
    exact hw.2 _ (K_iff.mp hx).1

/-- The removal of the all-ones line lowers the characteristic minimum by one
in the scaled pairing. -/
theorem K_min (hE : E.IsCode) (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2 = 1) :
    (∃ w, ScaledChar E.K w ∧ dotI w w = (n : Int)*(n - 1 - 8*E.d)) ∧
      ∀ w, ScaledChar E.K w → (n : Int)*(n - 1 - 8*E.d) ≤ dotI w w := by
  obtain ⟨⟨v, hv, he⟩, hmin⟩ := hE.L_min hn hm hodd
  have hlow (w : IntVec n) (hw : ScaledChar E.K w) : (n : Int)*(n - 1 - 8*E.d) ≤ dotI w w := by
    have h := hmin _ (hE.K_to_L_char hw)
    simp only [dotI_add_left, dotI_add_right] at h
    simp only [dotI_ones_left, dotI_ones_right, hw.1.2.1, sum_ones] at h
    grind
  obtain ⟨c, hc, hco⟩ := hE.char_mean (by omega) hv
  have hw := hE.L_to_K_char hv hc
  refine ⟨⟨_, hw, Int.le_antisymm ?_ (hlow _ hw)⟩, hlow⟩
  have hcpos := int_sq_pos (show c ≠ 0 by omega)
  have hbound := Int.mul_le_mul_of_nonneg_left (show 1 ≤ c*c by omega) (show (0 : Int) ≤ n by omega)
  simp only [dotI_sub_left, dotI_sub_right, dotI_smul_left, dotI_smul_right]
  simp only [dotI_ones_left, dotI_ones_right, sum_ones, hc, he]
  grind

end ModCode.IsCode

end FJ.Combinatorics.PartialHadamards
