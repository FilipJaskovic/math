import FJ.Combinatorics.PartialHadamards.PaleyRank

/-!
# Index of the five-line code in the Paley completion
-/

namespace FJ.Combinatorics.PartialHadamards.Paley

open FJ.Lattices.LongShadows

private theorem combination_zero {x : IntVec 28} (hz : Ω x = fun _ => 0) (j : Fin 23) :
    dotI x (combination j) % 7 = 0 := by
  have he (i : Fin 3) : dotI x (R ⟨i.val, by omega⟩) % 7 = 0 :=
    mod7_zero.mp (congrFun hz i)
  have h0 : (7 : Int) ∣ dotI x (R 0) := Int.dvd_of_emod_eq_zero (he 0)
  have h1 : (7 : Int) ∣ dotI x (R 1) := Int.dvd_of_emod_eq_zero (he 1)
  have h2 : (7 : Int) ∣ dotI x (R 2) := Int.dvd_of_emod_eq_zero (he 2)
  simp only [combination, dotI_add_right, dotI_smul_right]
  exact Int.emod_eq_zero_of_dvd (Int.dvd_add (Int.dvd_mul_of_dvd_right h0)
    (Int.dvd_add (Int.dvd_mul_of_dvd_right h1) (Int.dvd_mul_of_dvd_right h2)))

theorem Ω_kernel {x : IntVec 28} (hx : x ∈ H) : Ω x = (fun _ => 0) ↔ x ∈ C := by
  constructor
  · intro hz
    apply mem_C.mpr
    intro i
    by_cases h : i.val < 5
    · rw [M, if_pos h]
      exact mem_H.mp hx i
    · let j : Fin 23 := ⟨i.val - 5, by omega⟩
      have hh := Int.emod_eq_zero_of_dvd (code_H.orth hx (relation_mem j))
      rw [dotI_sub_right] at hh
      have he := combination_zero hz j
      rw [M, if_neg h]
      change dotI x (R j) % 7 = 0
      omega
  · intro hc
    funext j
    apply mod7_zero.mpr
    rw [← M_last]
    exact mem_C.mp hc _

theorem Ω_eq_iff {x y : IntVec 28} (hx : x ∈ H) (hy : y ∈ H) :
    Ω x = Ω y ↔ subInt x y ∈ C :=
  (Ω_eq_zero_iff x y).trans (Ω_kernel (H.sub_mem hx hy))

private theorem sum_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i % 7 = g i % 7) :
    sumFinInt f % 7 = sumFinInt g % 7 := by
  unfold sumFinInt
  induction List.finRange n with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons, List.map_cons, sumListInt_cons, sumListInt_cons,
      Int.add_emod, h, ih, ← Int.add_emod]

private def lift (c : IntVec 3) := linCombInt c witness

private theorem lift_mem (c : IntVec 3) : lift c ∈ H := H.linComb_mem c _ witness_mem

private theorem lift_value (c : IntVec 3) (i : Fin 3) : Ω (lift c) i = mod7 (c i) := by
  rw [Ω, lift, dotI_linComb_left, Fin.ext_iff, ← Int.ofNat_inj, mod7_val, mod7_val]
  conv => rhs; rw [← sumFinInt_single i c]
  apply sum_congr
  intro j
  rw [Int.mul_emod, witness_pairings]
  split <;> simp

private def digits (a : Fin 3 → Fin 7) : IntVec 3 := fun i => (a i).val

private theorem digits_mem (a : Fin 3 → Fin 7) : digits a ∈ ModCode.allWords 7 3 :=
  ModCode.mem_allWords.mpr fun i => by unfold digits; omega

private theorem lift_digits (a : Fin 3 → Fin 7) : Ω (lift (digits a)) = a := by
  funext i
  rw [lift_value, Fin.ext_iff, ← Int.ofNat_inj, mod7_val]
  unfold digits; omega

theorem Ω_surj (a : Fin 3 → Fin 7) : ∃ x ∈ H, Ω x = a :=
  ⟨lift (digits a), lift_mem _, lift_digits _⟩

/-- The three quotient coordinates give a transversal of size seven cubed. -/
theorem index : C.index H = 7^3 := by
  rw [ModCode.index_symm (by decide) code_C.selfDual code_H.selfDual]
  apply (H.indexEq_iff C (by decide)).mp
  refine ⟨(ModCode.allWords 7 3).map lift, ?_, ?_, ?_, ?_⟩
  · rw [List.length_map, ModCode.allWords_length]
  · intro x hx
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hx
    exact lift_mem c
  · apply List.pairwise_map.mpr
    apply (ModCode.allWords_nodup 7 3).imp_of_mem
    intro a b ha hb hne he
    have hh := (Ω_eq_iff (lift_mem a) (lift_mem b)).mpr he
    apply hne
    funext i
    have e := congrFun hh i
    rw [lift_value, lift_value, Fin.ext_iff, ← Int.ofNat_inj, mod7_val, mod7_val] at e
    have := ModCode.mem_allWords.mp ha i
    have := ModCode.mem_allWords.mp hb i
    omega
  · intro x hx
    refine ⟨_, List.mem_map.mpr ⟨digits (Ω x), digits_mem _, rfl⟩, ?_⟩
    exact (Ω_eq_iff hx (lift_mem _)).mp (lift_digits _).symm

end FJ.Combinatorics.PartialHadamards.Paley
