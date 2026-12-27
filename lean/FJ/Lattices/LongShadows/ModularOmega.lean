import FJ.Lattices.LongShadows.Modular

/-!
# Number of prime factors with multiplicity

The path-length argument in Paper III §2 needs only the length of a prime
factorization. We prove that length is independent of the order and choice
of factors by removing a common prime from two products.
-/

namespace FJ.Lattices.LongShadows

theorem Prime.pos {p : Nat} (hp : Prime p) : 0 < p :=
  Nat.lt_trans Nat.zero_lt_one hp.1

theorem Prime.dvd_mul {p a b : Nat} (hp : Prime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · exact Or.inr ((hp.coprime_of_not_dvd ha).dvd_of_dvd_mul_left h)

theorem Prime.eq_of_dvd {p q : Nat} (hp : Prime p) (hq : Prime q) (h : p ∣ q) : p = q :=
  (hq.2 p h).resolve_left (Nat.ne_of_gt hp.1)

theorem exists_prime_factorization {n : Nat} (hn : 0 < n) :
    ∃ l : List Nat, (∀ p ∈ l, Prime p) ∧ l.prod = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : 1 < n
    · obtain ⟨p, hp, m, rfl⟩ := exists_prime_factor h
      have hm := Nat.pos_of_dvd_of_pos (Nat.dvd_mul_left m p) hn
      have hlt : m < p * m := by simpa using Nat.mul_lt_mul_of_pos_right hp.1 hm
      obtain ⟨l, hl, he⟩ := ih m hlt hm
      exact ⟨p :: l, List.forall_mem_cons.mpr ⟨hp, hl⟩, by rw [List.prod_cons, he]⟩
    · exact ⟨[], by simp, by rw [List.prod_nil]; omega⟩

private theorem remove_prime_factor {p : Nat} (hp : Prime p) {l : List Nat}
    (hl : ∀ q ∈ l, Prime q) (hd : p ∣ l.prod) :
    ∃ t : List Nat, (∀ q ∈ t, Prime q) ∧ l.prod = p * t.prod ∧ l.length = t.length + 1 := by
  induction l with
  | nil =>
    rw [List.prod_nil] at hd
    exact False.elim (Nat.ne_of_gt hp.1 (Nat.eq_one_of_dvd_one hd))
  | cons q l ih =>
    obtain ⟨hq, hl⟩ := List.forall_mem_cons.mp hl
    rw [List.prod_cons] at hd
    rcases hp.dvd_mul hd with hq' | hl'
    · exact ⟨l, hl, by rw [List.prod_cons, hp.eq_of_dvd hq hq'], rfl⟩
    · obtain ⟨t, ht, he, hlen⟩ := ih hl hl'
      refine ⟨q :: t, List.forall_mem_cons.mpr ⟨hq, ht⟩, ?_, by simp [hlen]⟩
      rw [List.prod_cons, List.prod_cons, he, Nat.mul_left_comm q p]

private theorem prime_factorization_length {l t : List Nat} (hl : ∀ p ∈ l, Prime p)
    (ht : ∀ p ∈ t, Prime p) (he : l.prod = t.prod) : l.length = t.length := by
  induction l generalizing t with
  | nil =>
    cases t with
    | nil => rfl
    | cons q t =>
      have hq := ht q List.mem_cons_self
      rw [List.prod_nil, List.prod_cons] at he
      exact False.elim (Nat.ne_of_gt hq.1 (Nat.eq_one_of_dvd_one ⟨t.prod, he⟩))
  | cons p l ih =>
    obtain ⟨hp, hl⟩ := List.forall_mem_cons.mp hl
    rw [List.prod_cons] at he
    obtain ⟨u, hu, he', hlen⟩ := remove_prime_factor hp ht ⟨l.prod, he.symm⟩
    have hu' := Nat.eq_of_mul_eq_mul_left hp.pos (he.trans he')
    rw [List.length_cons, ih hl hu hu', hlen]

/-- Number of prime factors with multiplicity, extended by zero at zero. -/
noncomputable def Ω (n : Nat) : Nat :=
  if h : 0 < n then (Classical.choose (exists_prime_factorization h)).length else 0

/-- Any prime factorization computes `Ω`. -/
theorem omega_prod_primes {l : List Nat} (hl : ∀ p ∈ l, Prime p) :
    Ω l.prod = l.length := by
  have hn : 0 < l.prod := by
    induction l with
    | nil => exact Nat.zero_lt_one
    | cons p l ih =>
      obtain ⟨hp, hl⟩ := List.forall_mem_cons.mp hl
      rw [List.prod_cons]
      exact Nat.mul_pos hp.pos (ih hl)
  rw [Ω, dif_pos hn]
  have h := Classical.choose_spec (exists_prime_factorization hn)
  exact prime_factorization_length h.1 hl h.2

theorem omega_one : Ω 1 = 0 := omega_prod_primes (l := []) (by simp)

theorem Prime.omega {p : Nat} (hp : Prime p) : Ω p = 1 := by
  simpa using omega_prod_primes (l := [p]) (by simpa using hp)

theorem omega_mul {a b : Nat} (ha : 0 < a) (hb : 0 < b) : Ω (a * b) = Ω a + Ω b := by
  obtain ⟨l, hl, rfl⟩ := exists_prime_factorization ha
  obtain ⟨t, ht, rfl⟩ := exists_prime_factorization hb
  rw [← List.prod_append, omega_prod_primes (List.forall_mem_append.mpr ⟨hl, ht⟩),
    omega_prod_primes hl, omega_prod_primes ht, List.length_append]

theorem omega_le_of_dvd {a b : Nat} (hb : 0 < b) (h : a ∣ b) : Ω a ≤ Ω b := by
  have ha := Nat.pos_of_dvd_of_pos h hb
  obtain ⟨c, rfl⟩ := h
  have hc := Nat.pos_of_dvd_of_pos (Nat.dvd_mul_left c a) hb
  rw [omega_mul ha hc]
  omega

theorem omega_pow {a : Nat} (ha : 0 < a) (k : Nat) : Ω (a ^ k) = k * Ω a := by
  induction k with
  | zero => simp [omega_one]
  | succ k ih =>
    rw [Nat.pow_succ, omega_mul (Nat.pow_pos ha) ha, ih, Nat.succ_mul]

theorem Prime.omega_pow {p : Nat} (hp : Prime p) (k : Nat) : Ω (p ^ k) = k := by
  rw [FJ.Lattices.LongShadows.omega_pow hp.pos, hp.omega, Nat.mul_one]

end FJ.Lattices.LongShadows
