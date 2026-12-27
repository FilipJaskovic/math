import FJ.Combinatorics.PartialHadamards.CodeRowsBasic
import FJ.Combinatorics.PartialHadamards.PathsMoves

/-!
# Recovery of positive paths from their counted rows

The step from E to F is forced by any one new row. Retention gives nested
spans, so the extension at every stage can be made from the original code.
The factor count of the index then increases by one at every step.
-/

namespace FJ.Combinatorics.PartialHadamards.ModCode

open FJ.Lattices.LongShadows

variable {m n k l : Nat} {A E F G : ModCode m n} {x : IntVec n}

theorem mem_of_mem_rows (hx : x ∈ rows E) : x ∈ E := (mem_rows.mp hx).1.1

theorem mem_rows_of_mem (hx : x ∈ rows F) (he : x ∈ E) : x ∈ rows E := by
  obtain ⟨⟨_, hs, hb⟩, hn⟩ := mem_rows.mp hx
  exact mem_rows.mpr ⟨⟨he, hs, hb⟩, hn⟩

theorem not_mem_of_new (hx : x ∈ rows F) (hn : x ∉ rows E) : x ∉ E :=
  fun he => hn (mem_rows_of_mem hx he)

theorem balanced_of_new (hE : E.IsCode) (hx : x ∈ rows F) (hn : x ∉ rows E) :
    sumFinInt x = 0 := by
  have he := not_mem_of_new hx hn
  rcases (mem_rows.mp hx).1.2.2 with hb | rfl | rfl
  · exact hb
  · exact False.elim (he hE.ones_mem)
  · exact False.elim (he (E.neg_mem hE.ones_mem))

theorem rows_span_le (E : ModCode m n) : rowSpan m (rows E) ≤ E :=
  rowSpan_le fun _ hx => mem_of_mem_rows hx

theorem rows_span_mono (h : rows E ⊆ rows F) :
    rowSpan m (rows E) ≤ rowSpan m (rows F) :=
  rowSpan_le fun _ hx => mem_rowSpan m (h hx)

/-- Even when rows may be lost, one new line determines the entire neighbor. -/
theorem Neighbor.eq_adjoin (h : Neighbor E F) (hm : 0 < m)
    (hx : x ∈ rows F) (hn : x ∉ rows E) : F = E.adjoin x :=
  eq_adjoin_of_prime hm h.source.isIsotropic h.target.selfDual (h.symm hm).prime
    (mem_of_mem_rows hx) (not_mem_of_new hx hn)

theorem Neighbor.order_new (h : Neighbor E F) (hm : 0 < m)
    (hx : x ∈ rows F) (hn : x ∉ rows E) : E.order x = E.index F :=
  (order_of_prime_index hm (h.symm hm).prime (mem_of_mem_rows hx)
    (not_mem_of_new hx hn)).trans (index_symm hm h.target.selfDual h.source.selfDual)

theorem Neighbor.eq_extend_rows (h : Neighbor E F) (hm : 0 < m)
    (hx : x ∈ rows F) (hn : x ∉ rows E) : F = E.extend (rowSpan m (rows F)) :=
  eq_extend_of_prime hm h.source.isIsotropic h.target.selfDual (h.symm hm).prime
    (rows_span_le _) (fun hle => not_mem_of_new hx hn (hle (mem_rowSpan m hx)))

theorem PositiveMove.eq_extend_rows (h : PositiveMove E F) (hm : 0 < m) :
    F = E.extend (rowSpan m (rows F)) := by
  obtain ⟨_, hx, hn⟩ := h.exists_new
  exact h.toNeighbor.eq_extend_rows hm hx hn

/-- A positive move extends the nested spans and multiplies the cost from A. -/
theorem PositiveMove.recover (h : PositiveMove E F) (hm : 0 < m)
    (he : E = A.extend (rowSpan m (rows E))) :
    F = A.extend (rowSpan m (rows F)) ∧ A.index F = A.index E * E.index F := by
  have hle : rowSpan m (rows E) ≤ rowSpan m (rows F) := rows_span_mono h.retains
  have hi : (rowSpan m (rows F)).IsIsotropic :=
    IsIsotropic.of_le h.target.isIsotropic (rows_span_le _)
  have hf : F = A.extend (rowSpan m (rows F)) :=
    (h.eq_extend_rows hm).trans ((congrArg (fun B => B.extend (rowSpan m (rows F))) he).trans
      (extend_extend A hle hi))
  exact ⟨hf, by
    have hh := index_telescope A hm hle hi
    rwa [← he, ← hf] at hh⟩

namespace Path

private theorem positive_aux (h : Path PositiveMove E F k) (hm : 0 < m)
    (he : E = A.extend (rowSpan m (rows E))) :
    F = A.extend (rowSpan m (rows F)) ∧ Ω (A.index F) = Ω (A.index E) + k := by
  induction h with
  | nil => exact ⟨he, rfl⟩
  | @cons E B F k h _ ih =>
    obtain ⟨hb, hmul⟩ := h.recover hm he
    obtain ⟨hf, hlen⟩ := ih hb
    refine ⟨hf, ?_⟩
    rw [hlen, hmul, omega_mul (A.index_pos E hm) (E.index_pos B hm), h.prime.omega]
    omega

/-- The code reached after any positive prefix is recovered from its current rows. -/
theorem recover (h : Path PositiveMove E F k) (hm : 0 < m) (hE : E.IsCode) :
    F = E.extend (rowSpan m (rows F)) :=
  (h.positive_aux hm (extend_of_le hE.isIsotropic (rows_span_le E)).symm).1

theorem eq_of_rows_span (h : Path PositiveMove E F k) (h' : Path PositiveMove E G l)
    (hm : 0 < m) (hE : E.IsCode)
    (hspan : rowSpan m (rows F) = rowSpan m (rows G)) : F = G :=
  (h.recover hm hE).trans ((congrArg E.extend hspan).trans (h'.recover hm hE).symm)

/-- The number of positive moves is determined by the two endpoints. -/
theorem positive_length (h : Path PositiveMove E F k) (hm : 0 < m) (hE : E.IsCode) :
    Ω (E.index F) = k := by
  have he := (h.positive_aux hm (extend_of_le hE.isIsotropic (rows_span_le E)).symm).2
  rwa [E.index_self hm, omega_one, Nat.zero_add] at he

/-- Allowing losses cannot shorten a positive path to its own endpoint. -/
theorem positive_shortest (h : Path PositiveMove E F k) (hm : 0 < m) (hE : E.IsCode)
    (h' : Path Neighbor E F l) : k ≤ l := by
  rw [← h.positive_length hm hE]
  exact h'.length_ge hm

theorem index_dvd_pow (h : Path Neighbor E F k) (hm : Prime m) : E.index F ∣ m ^ k := by
  induction h with
  | nil E => rw [E.index_self hm.pos]; exact Nat.one_dvd _
  | @cons E B F k h _ ih =>
    have hp := h.prime.eq_of_dvd hm (h.dvd_modulus hm.pos)
    rw [Nat.pow_succ, Nat.mul_comm]
    refine Nat.dvd_trans (index_triangle E B F hm.pos) ?_
    rw [hp]
    exact Nat.mul_dvd_mul_left _ ih

end Path

/-- A divisor with the same prime-factor count is the whole number. -/
theorem eq_of_dvd_of_omega_eq {a b : Nat} (hb : 0 < b) (hd : a ∣ b)
    (he : Ω a = Ω b) : a = b := by
  have ha := Nat.pos_of_dvd_of_pos hd hb
  obtain ⟨c, rfl⟩ := hd
  have hc := Nat.pos_of_mul_pos_left hb
  rw [omega_mul ha hc] at he
  suffices c = 1 by rw [this, Nat.mul_one]
  apply Classical.byContradiction
  intro hn
  obtain ⟨p, hp, hd⟩ := exists_prime_factor (show 1 < c by omega)
  have hh := omega_le_of_dvd hc hd
  rw [hp.omega] at hh
  omega

theorem Path.positive_index_prime (h : Path PositiveMove E F k) (hm : Prime m) (hE : E.IsCode) :
    E.index F = m ^ k :=
  eq_of_dvd_of_omega_eq (Nat.pow_pos hm.pos) (h.moves.neighbors.index_dvd_pow hm)
    ((h.positive_length hm.pos hE).trans (hm.omega_pow k).symm)

end FJ.Combinatorics.PartialHadamards.ModCode
