import FJ.Combinatorics.PartialHadamards.PairedLetters
import FJ.Combinatorics.PartialHadamards.SignsRows

/-!
# Normalizing the paired signs

The two constant lines force both integer sums of any other counted word to
vanish. A real line is represented with first sign positive. The corresponding
letter there is either `1` or `i`, so one normalized word gives two real lines.
-/

namespace FJ.Combinatorics.PartialHadamards.Paired

open FJ.Lattices.LongShadows

variable {m r ν : Nat} {U V : ModCode m ν}
  {p : IntVec (ν + ν)} {z t : IntVec ν × IntVec ν}

theorem realRow_inj (he : realRow z = realRow t) : z = t := by
  obtain ⟨hl, hr⟩ := join_inj he
  apply Prod.ext <;> funext i <;>
    have h₁ := congrFun hl i <;> have h₂ := congrFun hr i <;>
    simp only [addInt, subInt] at h₁ h₂ <;> omega

theorem turn_inj (he : turn z = turn t) : z = t := by
  have he' : negInt z.2 = negInt t.2 := congrArg Prod.fst he
  refine Prod.ext (congrArg Prod.snd he) ?_
  funext i
  have := congrFun he' i
  simp only [negInt] at this
  omega

theorem sign_iff : IsSign p ↔ IsSign (left p) ∧ IsSign (right p) := by
  constructor
  · intro hp
    exact ⟨fun i => hp (i.castAdd ν), fun i => hp (Fin.natAdd ν i)⟩
  · rintro ⟨hl, hr⟩ i
    exact Fin.addCases (fun j => hl j) (fun j => hr j) i

theorem norm_iff : Normalized p ↔ ∀ i, i.val = 0 → left p i = 1 := by
  constructor
  · exact fun hp i hi => hp (i.castAdd ν) hi
  · intro hp i hi
    let j : Fin ν := ⟨0, by omega⟩
    rw [show i = j.castAdd ν by apply Fin.ext; exact hi]
    exact hp j rfl

theorem realRow_sign : IsSign (realRow z) ↔ ∀ i, Letter (z.1 i) (z.2 i) := by
  rw [sign_iff, realRow, left_join, right_join]
  exact ⟨fun ⟨hx, hy⟩ i => letter_of_signs (hx i) (hy i),
    fun h => ⟨fun i => (h i).signs.1, fun i => (h i).signs.2⟩⟩

/-- Recover `A=(x+y)/2` and `B=(x-y)/2` over the integers. -/
theorem exists_realRow (hp : IsSign p) : ∃ z, realRow z = p := by
  obtain ⟨hl, hr⟩ := sign_iff.mp hp
  let A : IntVec ν := fun i => (left p i + right p i) / 2
  let B : IntVec ν := fun i => (left p i - right p i) / 2
  have hx : addInt A B = left p := by
    funext i
    have := hl i
    have := hr i
    simp only [addInt, A, B]
    omega
  have hy : subInt A B = right p := by
    funext i
    have := hl i
    have := hr i
    simp only [subInt, A, B]
    omega
  exact ⟨(A, B), by simp only [realRow, hx, hy, join_left_right]⟩

theorem realRow_sum (z : IntVec ν × IntVec ν) :
    sumFinInt (realRow z) = 2 * sumFinInt z.1 := by
  rw [realRow, sum_join]
  unfold addInt subInt
  rw [sumFinInt_add, sumFinInt_sub]
  omega

theorem realRow_dot_second (z : IntVec ν × IntVec ν) :
    dotI (realRow z) (second ν) = 2 * sumFinInt z.2 := by
  rw [realRow, second, dot_join, dotI_ones_right, dotI_neg_right, dotI_ones_right]
  unfold addInt subInt
  rw [sumFinInt_add, sumFinInt_sub]
  omega

theorem second_sign (ν : Nat) : IsSign (second ν) := by
  rw [sign_iff, second, left_join, right_join]
  exact ⟨fun _ => Or.inl rfl, fun _ => Or.inr rfl⟩

theorem second_sum (ν : Nat) : sumFinInt (second ν) = 0 := by
  rw [second, sum_join]
  unfold negInt
  rw [sumFinInt_neg]
  omega

theorem second_mem_rows (r : Nat) (hu : ones ν ∈ U) (hv : ones ν ∈ U.perp) :
    second ν ∈ rows (E r U) := by
  refine mem_rows.mpr ⟨⟨second_mem r hu hv, second_sign ν, .inl (second_sum ν)⟩, ?_⟩
  rw [norm_iff, second, left_join]
  exact fun _ _ => rfl

theorem Word.first_mem_rows (hz : Word r U z) (h : Root m r) :
    realRow z ∈ rows (E r U) := by
  refine mem_rows.mpr ⟨⟨h.realRow_mem.mpr ⟨hz.memU, hz.memV⟩, realRow_sign.mpr hz.letter,
    .inl (by rw [realRow_sum, hz.sumA]; rfl)⟩, ?_⟩
  rw [norm_iff, realRow, left_join]
  intro i hi
  rw [addInt, (hz.norm i hi).1, (hz.norm i hi).2]
  rfl

theorem Word.turn_mem_rows (hz : Word r U z) (h : Root m r) :
    realRow (turn z) ∈ rows (E r U) := by
  refine mem_rows.mpr ⟨⟨h.turn_mem.mpr (h.realRow_mem.mpr ⟨hz.memU, hz.memV⟩),
    realRow_sign.mpr (fun i => (hz.letter i).turn), .inl ?_⟩, ?_⟩
  · rw [realRow_sum]
    change 2 * sumFinInt (fun i => -z.2 i) = 0
    rw [sumFinInt_neg, hz.sumB]
    rfl
  · rw [norm_iff, realRow, left_join]
    intro i hi
    change -z.2 i + z.1 i = 1
    rw [(hz.norm i hi).1, (hz.norm i hi).2]
    rfl

private theorem normalized_cases (hp : Normalized (realRow z)) (hs : IsSign (realRow z))
    (hν : 0 < ν) :
    (∀ i, i.val = 0 → z.1 i = 1 ∧ z.2 i = 0) ∨
    (∀ i, i.val = 0 → z.1 i = 0 ∧ z.2 i = 1) := by
  let i₀ : Fin ν := ⟨0, hν⟩
  have h := realRow_sign.mp hs i₀
  rw [norm_iff, realRow, left_join] at hp
  have hh : z.1 i₀ + z.2 i₀ = 1 := hp i₀ rfl
  have h0 : (z.1 i₀ = 1 ∧ z.2 i₀ = 0) ∨ (z.1 i₀ = 0 ∧ z.2 i₀ = 1) := by
    unfold Letter at h
    omega
  rcases h0 with h0 | h0
  · exact .inl fun i hi => (show i₀ = i from Fin.ext hi.symm) ▸ h0
  · exact .inr fun i hi => (show i₀ = i from Fin.ext hi.symm) ▸ h0

namespace Root

variable (h : Root m r) (hm : 3 ≤ m) (hν : ν = 2 * m)
    (hu : ones ν ∈ U) (hv : ones ν ∈ U.perp)
include h hm hν hu hv

/-- Every counted line beyond the two constants comes from a normalized word. -/
theorem rows_cases (hp : p ∈ rows (E r U)) :
    p = ones (ν + ν) ∨ p = second ν ∨
      ∃ z, Word r U z ∧ (p = realRow z ∨ p = realRow (turn z)) := by
  by_cases ho : p = ones (ν + ν)
  · exact .inl ho
  by_cases he : p = second ν
  · exact .inr (.inl he)
  right
  right
  obtain ⟨⟨hmem, hs, _⟩, hn⟩ := mem_rows.mp hp
  obtain ⟨z, rfl⟩ := exists_realRow hs
  have hc := h.isCode hu hv
  have hlen : ν + ν = 4 * m := by omega
  have hA := hc.rows_orth hlen hm h.odd hp hc.ones_mem_rows ho
  have hB := hc.rows_orth hlen hm h.odd hp (second_mem_rows r hu hv) he
  rw [dotI_ones_right, realRow_sum] at hA
  rw [realRow_dot_second] at hB
  have hl := realRow_sign.mp hs
  rcases normalized_cases hn hs (by omega) with hz | hz
  · obtain ⟨h₁, h₂⟩ := h.realRow_mem.mp hmem
    exact ⟨z, ⟨hl, hz, by omega, by omega, h₁, h₂⟩, .inl rfl⟩
  · let z' := (z.2, negInt z.1)
    have hturn : turn z' = z := by
      apply Prod.ext
      · funext i; simp [turn, z', negInt]
      · rfl
    have hmem' : realRow z' ∈ E r U := h.turn_mem.mp (hturn ▸ hmem)
    obtain ⟨h₁, h₂⟩ := h.realRow_mem.mp hmem'
    refine ⟨z', ⟨?_, ?_, ?_, ?_, h₁, h₂⟩, .inr (by rw [hturn])⟩
    · intro i
      have := hl i
      simp only [z', negInt, Letter] at *
      omega
    · intro i hi
      have := hz i hi
      simp only [z', negInt]
      omega
    · change sumFinInt z.2 = 0
      omega
    · change sumFinInt (fun i => -z.1 i) = 0
      rw [sumFinInt_neg]
      omega

/-- Retention reduces to inclusion of normalized words. -/
theorem rows_mono (hu' : ones ν ∈ V) (hv' : ones ν ∈ V.perp)
    (hle : ∀ {z}, Word r U z → Word r V z) : rows (E r U) ⊆ rows (E r V) := by
  intro p hp
  rcases h.rows_cases hm hν hu hv hp with rfl | rfl | ⟨z, hz, rfl | rfl⟩
  · exact (h.isCode hu' hv').ones_mem_rows
  · exact second_mem_rows r hu' hv'
  · exact (hle hz).first_mem_rows h
  · exact (hle hz).turn_mem_rows h

end Root
end FJ.Combinatorics.PartialHadamards.Paired
