import FJ.Combinatorics.PartialHadamards.RecoveryBasic
import FJ.Combinatorics.PartialHadamards.SignsRows

/-!
# Distributing a prime-exponent budget

Each position has capacity c. The first c positive increments are
nondecreasing. Transferring one unit of budget from a smaller nonempty
position to a larger unfilled one cannot reduce their total gain.
The resulting periodic upper bound is superadditive on all budgets.
-/

namespace FJ.Combinatorics.PartialHadamards

open FJ.Lattices.LongShadows

variable {p c ℓ j k n : Nat} {G : Nat → Nat}

/-- The gain in a full block is ℓ. -/
structure GainLaw (G : Nat → Nat) (c ℓ : Nat) : Prop where
  capacity : 0 < c
  start : G 0 = 0
  period : ∀ j, G (c+j) = ℓ + G j
  positive : ∀ x, x < c → G x < G (x+1)
  exchange : ∀ x y, x ≤ y → y < c → G (x+1) + G y ≤ G x + G (y+1)

namespace GainLaw

variable (h : GainLaw G c ℓ)

include h

theorem full : G c = ℓ := by simpa only [Nat.add_zero, h.start] using h.period 0

theorem blocks (k e : Nat) : G (k*c+e) = k*ℓ + G e := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, Nat.succ_mul, Nat.add_comm (k*c) c, Nat.add_assoc, h.period, ih]
    omega

theorem multiple (k : Nat) : G (c*k) = ℓ*k := by
  rw [Nat.mul_comm c, Nat.mul_comm ℓ]
  simpa only [Nat.add_zero, h.start] using h.blocks k 0

theorem step (j : Nat) : G j < G (j+1) := by
  have he : G (j/c*c+j%c) < G (j/c*c+j%c+1) := by
    rw [h.blocks, Nat.add_assoc, h.blocks]
    exact Nat.add_lt_add_left (h.positive _ (Nat.mod_lt j h.capacity)) _
  rwa [Nat.div_add_mod'] at he

theorem mono (hjk : j ≤ k) : G j ≤ G k := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hjk
  clear hjk
  induction a with
  | zero => exact Nat.le_refl _
  | succ a ih => exact Nat.le_trans ih (Nat.le_of_lt (h.step _))

theorem strict (hjk : j < k) : G j < G k :=
  Nat.lt_of_lt_of_le (h.step j) (h.mono hjk)

theorem le_iff : G j ≤ G k ↔ j ≤ k :=
  ⟨fun hle => Nat.le_of_not_gt fun hgt => Nat.not_lt_of_ge hle (h.strict hgt), h.mono⟩

private theorem exchange_all (x y : Nat) (hxy : x ≤ y) (hy : y ≤ c) :
    G x + G y ≤ G (x+y) := by
  induction x generalizing y with
  | zero => rw [h.start, Nat.zero_add, Nat.zero_add]; exact Nat.le_refl _
  | succ x ih =>
    rcases Nat.lt_or_eq_of_le hy with hy | rfl
    · have h₁ := h.exchange x y (by omega) hy
      have h₂ := ih (y+1) (by omega) (by omega)
      rw [show x+1+y = x+(y+1) by omega]
      exact Nat.le_trans h₁ h₂
    · rw [Nat.add_comm (x+1) y, h.period, h.full, Nat.add_comm]
      exact Nat.le_refl _

theorem superadditive (x y : Nat) : G x + G y ≤ G (x+y) := by
  have local_bound : ∀ a b, a < c → b < c → G a + G b ≤ G (a+b) := by
    intro a b ha hb
    rcases Nat.le_total a b with hab | hba
    · exact h.exchange_all _ _ hab (Nat.le_of_lt hb)
    · rw [Nat.add_comm, Nat.add_comm a b]
      exact h.exchange_all _ _ hba (Nat.le_of_lt ha)
  have he : G (x/c*c+x%c) + G (y/c*c+y%c) ≤
      G (x/c*c+x%c+(y/c*c+y%c)) := by
    rw [show x/c*c+x%c+(y/c*c+y%c) = x/c*c+(y/c*c+(x%c+y%c)) by omega,
      h.blocks, h.blocks, h.blocks, h.blocks]
    have := local_bound _ _ (Nat.mod_lt x h.capacity) (Nat.mod_lt y h.capacity)
    omega
  rwa [Nat.div_add_mod', Nat.div_add_mod'] at he

theorem sum_le {α : Type} (l : List α) (f : α → Nat) :
    (l.map (fun x => G (f x))).sum ≤ G (l.map f).sum := by
  induction l with
  | nil => simp [h.start]
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.le_trans (Nat.add_le_add_left ih _) (h.superadditive _ _)

/-- Filling positions successively attains the bound. The budget of each
position stays within its local capacity. -/
theorem distribute {α : Type} (l : List α) (hl : l.Nodup) (hj : j ≤ c*l.length) :
    ∃ b : α → Nat, (∀ i, b i ≤ c) ∧ (∀ i, i ∉ l → b i = 0) ∧
      (l.map b).sum = j ∧ (l.map (fun i => G (b i))).sum = G j := by
  classical
  induction l generalizing j with
  | nil =>
    simp only [List.length_nil, Nat.mul_zero] at hj
    have e : j = 0 := by omega
    exact ⟨fun _ => 0, fun _ => Nat.zero_le _, fun _ _ => rfl, e.symm, by rw [e, h.start]; rfl⟩
  | cons x l ih =>
    rw [List.length_cons, Nat.mul_succ] at hj
    obtain ⟨hx, hd⟩ := List.nodup_cons.mp hl
    obtain ⟨b, hb, ho, hs, hg⟩ := ih hd (j := j-c) (by omega)
    let b' := fun i => if i = x then min c j else b i
    have he : ∀ i ∈ l, b' i = b i :=
      fun i hi => if_neg (fun hh : i = x => hx (hh ▸ hi))
    have hx' : b' x = min c j := if_pos rfl
    have hb' : l.map b' = l.map b := List.map_congr_left he
    have hg' : l.map (fun i => G (b' i)) = l.map (fun i => G (b i)) :=
      List.map_congr_left fun i hi => congrArg G (he i hi)
    refine ⟨b', ?_, ?_, ?_, ?_⟩
    · intro i
      unfold b'; split
      · exact Nat.min_le_left _ _
      · exact hb _
    · intro i hi
      have hne : i ≠ x := fun h => hi (List.mem_cons.mpr (Or.inl h))
      exact (if_neg hne).trans (ho i (fun h => hi (List.mem_cons_of_mem _ h)))
    · rw [List.map_cons, List.sum_cons, hx', hb', hs]; omega
    · rw [List.map_cons, List.sum_cons, hx', hg', hg]
      rcases Nat.le_total j c with hjc | hcj
      · rw [Nat.min_eq_right hjc, Nat.sub_eq_zero_of_le hjc, h.start, Nat.add_zero]
      · rw [Nat.min_eq_left hcj, h.full, ← h.period, Nat.add_sub_of_le hcj]

end GainLaw

namespace ModCode

theorem gain20_law : GainLaw gain20 2 18 := by
  refine ⟨by decide, rfl, ?_, ?_, ?_⟩
  · intro j
    unfold gain20
    rw [show (2+j)%2 = j%2 by omega]; omega
  · intro x hx
    exact (by decide : ∀ i : Fin 2, gain20 i < gain20 (i.val+1)) ⟨x, hx⟩
  · intro x y he hy
    exact (by decide : ∀ i j : Fin 2, i.val ≤ j.val →
      gain20 (i.val+1) + gain20 j ≤ gain20 i + gain20 (j.val+1))
      ⟨x, by omega⟩ ⟨y, hy⟩ he

theorem gain28_law : GainLaw gain28 3 23 := by
  refine ⟨by decide, rfl, ?_, ?_, ?_⟩
  · intro j
    unfold gain28
    rw [show (3+j)%3 = j%3 by omega]; omega
  · intro x hx
    exact (by decide : ∀ i : Fin 3, gain28 i < gain28 (i.val+1)) ⟨x, hx⟩
  · intro x y he hy
    exact (by decide : ∀ i j : Fin 3, i.val ≤ j.val →
      gain28 (i.val+1) + gain28 j ≤ gain28 i + gain28 (j.val+1))
      ⟨x, by omega⟩ ⟨y, hy⟩ he

/-- All factors of an index over a prime modulus are that prime. -/
theorem index_prime_pow (C F : ModCode p n) (hp : Prime p) :
    C.index F = p ^ Ω (C.index F) := by
  obtain ⟨l, hl, he⟩ := exists_prime_factorization (C.index_pos F hp.pos)
  have hd : ∀ a ∈ l, a ∣ l.prod := by
    intro a ha
    clear he hl
    induction l with
    | nil => cases ha
    | cons b l ih =>
      rw [List.prod_cons]
      rcases List.mem_cons.mp ha with rfl | ha
      · exact Nat.dvd_mul_right _ _
      · exact Nat.dvd_trans (ih ha) (Nat.dvd_mul_left _ _)
  have hp' : ∀ a ∈ l, a = p := by
    intro a ha
    exact (hl _ ha).eq_of_dvd hp (prime_dvd_modulus hp.pos (hl _ ha)
      (show a ∣ C.index F by rw [← he]; exact hd _ ha))
  rw [← he, omega_prod_primes hl]
  clear he hl hd
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.length_cons, List.prod_cons, hp' a List.mem_cons_self,
      ih (fun b hb => hp' b (List.mem_cons_of_mem _ hb)), Nat.pow_succ, Nat.mul_comm]

/-- Comparison with the profile beyond capacity uses only the width bound. -/
theorem LocalProfile.bound {C F : ModCode p n} (h : LocalProfile C c G)
    (hG : GainLaw G c ℓ) (hℓ : C.r = ℓ) (hn : n = 4*p) (hp : 3 ≤ p) (ho : p%2 = 1)
    (hF : F.IsCode) (hr : rows C ⊆ rows F) (hi : C.index F ≤ p^j) :
    F.t ≤ C.t + G j := by
  rcases Nat.le_total j c with hj | hj
  · exact h.upper F hF hr j hj hi
  · have hc := hG.mono hj
    rw [hG.full] at hc
    have := h.code.t_add_r hn hp ho
    have := hF.t_le hn hp ho
    omega

end ModCode
end FJ.Combinatorics.PartialHadamards
