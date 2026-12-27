import FJ.Combinatorics.PartialHadamards.PathsDual
import FJ.Combinatorics.PartialHadamards.SignsBasic

/-!
# Neighbor changes, moves and paths

Every neighbor contains the all-ones vector on both sides. A move retains
all currently counted lines. A positive move also gains a new line. A path
records its number of successive changes, with the empty path allowed.
-/

namespace FJ.Combinatorics.PartialHadamards.ModCode

open FJ.Lattices.LongShadows

variable {m n m' n' k l : Nat} {C D E F G : ModCode m n}

/-- A prime-index change, allowing losses of counted rows. -/
structure Neighbor (E F : ModCode m n) : Prop where
  source : E.IsCode
  target : F.IsCode
  prime : Prime (E.index F)

/-- A prime-index change retaining all current lines. -/
structure Move (E F : ModCode m n) : Prop extends Neighbor E F where
  retains : rows E ⊆ rows F

/-- A move with at least one new counted line. -/
structure PositiveMove (E F : ModCode m n) : Prop extends Move E F where
  gain : E.t < F.t

theorem Neighbor.symm (h : Neighbor E F) (hm : 0 < m) : Neighbor F E := by
  refine ⟨h.target, h.source, ?_⟩
  rw [index_symm hm h.target.selfDual h.source.selfDual]
  exact h.prime

theorem Neighbor.dvd_modulus (h : Neighbor E F) (hm : 0 < m) : E.index F ∣ m :=
  prime_dvd_modulus hm h.prime (Nat.dvd_refl _)

theorem Move.gain_iff (h : Move E F) :
    E.t < F.t ↔ ∃ x ∈ rows F, x ∉ rows E := by
  constructor
  · intro ht
    apply Classical.byContradiction
    intro hn
    have hs : rows F ⊆ rows E := fun {x} hx =>
      Classical.byContradiction fun he => hn ⟨x, hx, he⟩
    exact Nat.not_lt_of_ge ((rows_nodup F).length_le_of_subset hs) ht
  · rintro ⟨x, hx, hn⟩
    have hd := List.nodup_cons.mpr ⟨hn, rows_nodup E⟩
    have hs : x :: rows E ⊆ rows F := by
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hx
      · exact h.retains hy
    exact hd.length_le_of_subset hs

theorem PositiveMove.exists_new (h : PositiveMove E F) : ∃ x ∈ rows F, x ∉ rows E :=
  h.toMove.gain_iff.mp h.gain

/-- Existence of a path with prescribed step relation and length. -/
inductive Path (R : ModCode m n → ModCode m n → Prop) :
    ModCode m n → ModCode m n → Nat → Prop
  | nil (E : ModCode m n) : Path R E E 0
  | cons {E F G : ModCode m n} {k : Nat} : R E F → Path R F G k → Path R E G (k + 1)

namespace Path

variable {R S : ModCode m n → ModCode m n → Prop}

theorem single (h : R E F) : Path R E F 1 := .cons h (.nil _)

theorem trans (h : Path R E F k) (h' : Path R F G l) : Path R E G (k + l) := by
  induction h with
  | nil => simpa only [Nat.zero_add] using h'
  | cons h _ ih =>
    rw [Nat.succ_add]
    exact .cons h (ih h')

theorem snoc (h : Path R E F k) (h' : R F G) : Path R E G (k + 1) :=
  h.trans (single h')

theorem mono (h : Path R E F k) (hR : ∀ {A B}, R A B → S A B) : Path S E F k := by
  induction h with
  | nil => exact .nil _
  | cons h _ ih => exact .cons (hR h) ih

theorem map (h : Path R E F k) (f : ModCode m n → ModCode m' n')
    {T : ModCode m' n' → ModCode m' n' → Prop}
    (hR : ∀ {A B}, R A B → T (f A) (f B)) : Path T (f E) (f F) k := by
  induction h with
  | nil => exact .nil _
  | cons h _ ih => exact .cons (hR h) ih

theorem reverse (h : Path R E F k) (hs : ∀ {A B}, R A B → S B A) :
    Path S F E k := by
  induction h with
  | nil => exact .nil _
  | cons h _ ih => exact ih.snoc (hs h)

theorem moves (h : Path PositiveMove E F k) : Path Move E F k :=
  h.mono (fun hp => hp.toMove)

theorem neighbors (h : Path Move E F k) : Path Neighbor E F k :=
  h.mono (fun hp => hp.toNeighbor)

theorem retains (h : Path Move E F k) : rows E ⊆ rows F := by
  induction h with
  | nil => exact fun _ hx => hx
  | cons h _ ih => exact fun _ hx => ih (h.retains hx)

theorem target_code (h : Path Neighbor E F k) (hE : E.IsCode) : F.IsCode := by
  induction h with
  | nil => exact hE
  | cons h _ ih => exact ih h.target

/-- Each endpoint factor occurs among the edge indices with sufficient multiplicity. -/
theorem index_dvd_prod (h : Path Neighbor E F k) (hm : 0 < m) :
    ∃ ps : List Nat, ps.length = k ∧ (∀ p ∈ ps, Prime p ∧ p ∣ m) ∧ E.index F ∣ ps.prod := by
  induction h with
  | nil E => exact ⟨[], rfl, by simp, by rw [E.index_self hm]; exact Nat.one_dvd _⟩
  | @cons E A F k h _ ih =>
    obtain ⟨ps, hlen, hp, hd⟩ := ih
    refine ⟨E.index A :: ps, by simp [hlen], List.forall_mem_cons.mpr
      ⟨⟨h.prime, h.dvd_modulus hm⟩, hp⟩, ?_⟩
    exact Nat.dvd_trans (index_triangle E A F hm) (Nat.mul_dvd_mul_left _ hd)

/-- No path of neighbors, even allowing losses, beats the factor count. -/
theorem length_ge (h : Path Neighbor E F k) (hm : 0 < m) : Ω (E.index F) ≤ k := by
  obtain ⟨ps, rfl, hp, hd⟩ := h.index_dvd_prod hm
  have hpos : 0 < ps.prod := by
    clear h hd
    induction ps with
    | nil => exact Nat.zero_lt_one
    | cons p ps ih =>
      obtain ⟨⟨hpr, _⟩, hps⟩ := List.forall_mem_cons.mp hp
      exact Nat.mul_pos hpr.pos (ih hps)
  have he := omega_prod_primes (l := ps) (fun p hx => (hp p hx).1)
  exact he ▸ omega_le_of_dvd hpos hd

end Path

/-- Lifting a nested chain needs only a check on the intermediate prime steps. -/
theorem path_of_nested (hm : 0 < m) (hcd : C ≤ D) (f : ModCode m n → ModCode m' n')
    (R : ModCode m' n' → ModCode m' n' → Prop)
    (hstep : ∀ {A B}, C ≤ A → A ≤ B → B ≤ D → Prime (B.index A) → R (f A) (f B)) :
    Path R (f C) (f D) (Ω (D.index C)) := by
  induction hi : D.index C using Nat.strongRecOn generalizing C with
  | ind i ih =>
    by_cases he : D.index C = 1
    · have h := le_antisymm hcd ((D.index_eq_one_iff C hm).mp he)
      rw [← hi, he, omega_one, h]
      exact .nil _
    have hgt : 1 < D.index C := by have := D.index_pos C hm; omega
    obtain ⟨p, hp, hd⟩ := exists_prime_factor hgt
    obtain ⟨A, hca, had, ha⟩ := exists_prime_step hm hcd hp hd
    have hmul := index_mul_index hm had hca
    rw [ha] at hmul
    have hlt : D.index A < i := by
      rw [← hi, ← hmul]
      simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left hp.1 (D.index_pos A hm)
    rw [← hi, ← hmul, omega_mul (D.index_pos A hm) hp.pos, hp.omega]
    refine .cons (hstep C.le_refl hca had (ha ▸ hp)) (ih (D.index A) hlt had ?_ rfl)
    exact fun h₁ h₂ h₃ h₄ => hstep (le_trans hca h₁) h₂ h₃ h₄

end FJ.Combinatorics.PartialHadamards.ModCode
