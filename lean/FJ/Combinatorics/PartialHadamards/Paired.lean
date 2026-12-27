import FJ.Combinatorics.PartialHadamards.PairedRows

/-!
# The initial two-line code

The first projection is constant modulo the modulus. Since it distinguishes the
four possible letters, the two real halves of each sign must be constant. The
argument works at every positive half length divisible by the odd modulus.
-/

namespace FJ.Combinatorics.PartialHadamards.Paired

open FJ.Lattices.LongShadows

variable {m r ν : Nat} {p : IntVec (ν + ν)}

/-- Start the paired-coordinate construction with just the constant vectors
in the first projection. -/
def initial (m r ν : Nat) : ModCode m (ν + ν) := E r (ModCode.line m (ones ν))

theorem ones_mem_line_perp (hd : m ∣ ν) : ones ν ∈ (ModCode.line m (ones ν)).perp := by
  rw [ModCode.mem_perp_line, dotI_ones_right, sum_ones]
  exact Int.natCast_dvd_natCast.mpr hd

theorem line_constant {x : IntVec ν} (hx : x ∈ ModCode.line m (ones ν)) (i j : Fin ν) :
    (m : Int) ∣ x i - x j := by
  have hp : subInt (unitInt i) (unitInt j) ∈ (ModCode.line m (ones ν)).perp := by
    rw [ModCode.mem_perp_line, dotI_sub_left, dotI_unit_left, dotI_unit_left]
    exact Int.dvd_zero _
  have hh := hp hx
  rwa [dotI_sub_left, dotI_unit_left, dotI_unit_left] at hh

namespace Root

variable (h : Root m r)
include h

theorem initial_isCode (hd : m ∣ ν) : (initial m r ν).IsCode :=
  h.isCode (ModCode.mem_line _ _) (ones_mem_line_perp hd)

theorem initial_constant (hm : 3 ≤ m) (hp : p ∈ initial m r ν) (hs : IsSign p)
    (i j : Fin ν) : left p i = left p j ∧ right p i = right p j := by
  obtain ⟨z, rfl⟩ := exists_realRow hs
  have hu := (h.realRow_mem.mp (show realRow z ∈ E r (ModCode.line m (ones ν)) from hp)).1
  have hl := realRow_sign.mp hs
  obtain ⟨ha, hb⟩ := h.letter_eq hm (hl i) (hl j) (line_constant hu i j)
  simp only [realRow, left_join, right_join, addInt, subInt, ha, hb, and_self]

theorem initial_normalized (hm : 3 ≤ m) (hn : 0 < ν)
    (hp : p ∈ initial m r ν) (hs : IsSign p) (hN : Normalized p) :
    p = ones (ν + ν) ∨ p = second ν := by
  let i₀ : Fin ν := ⟨0, hn⟩
  have hl : left p = ones ν := funext fun i =>
    (h.initial_constant hm hp hs i i₀).1.trans (norm_iff.mp hN i₀ rfl)
  rcases (sign_iff.mp hs).2 i₀ with he | he
  · have hr : right p = ones ν := funext fun i => (h.initial_constant hm hp hs i i₀).2.trans he
    left
    rw [← join_left_right p, hl, hr]
    exact join_left_right (ones (ν + ν))
  · have hr : right p = negInt (ones ν) :=
      funext fun i => (h.initial_constant hm hp hs i i₀).2.trans he
    right
    rw [← join_left_right p, hl, hr, second]

/-- These four signs are all the signs in the initial module,
even before restricting to counted lines. -/
theorem initial_signs (hm : 3 ≤ m) (hn : 0 < ν) (hd : m ∣ ν) :
    p ∈ initial m r ν ∧ IsSign p ↔
      p = ones (ν + ν) ∨ p = negInt (ones (ν + ν)) ∨
      p = second ν ∨ p = negInt (second ν) := by
  constructor
  · rintro ⟨hp, hs⟩
    rcases hs.normalized_or_neg with hN | hN
    · rcases h.initial_normalized hm hn hp hs hN with he | he
      · exact .inl he
      · exact .inr (.inr (.inl he))
    · have hneg : negInt (negInt p) = p := by funext i; simp [negInt]
      rcases h.initial_normalized hm hn ((initial m r ν).neg_mem hp) hs.neg hN with he | he
      · exact .inr (.inl (hneg.symm.trans (congrArg negInt he)))
      · exact .inr (.inr (.inr (hneg.symm.trans (congrArg negInt he))))
  · have ho := (h.initial_isCode hd).ones_mem
    have hs : second ν ∈ initial m r ν := second_mem r (ModCode.mem_line _ _) (ones_mem_line_perp hd)
    have h₁ : IsSign (ones (ν + ν)) := fun _ => .inl rfl
    rintro (rfl | rfl | rfl | rfl)
    · exact ⟨ho, h₁⟩
    · exact ⟨(initial m r ν).neg_mem ho, h₁.neg⟩
    · exact ⟨hs, second_sign ν⟩
    · exact ⟨(initial m r ν).neg_mem hs, (second_sign ν).neg⟩

theorem no_initial_word (hm : 3 ≤ m) (hn : 0 < ν) {z : IntVec ν × IntVec ν} :
    ¬ Word r (ModCode.line m (ones ν)) z := by
  intro hz
  obtain ⟨⟨hp, hs, _⟩, hN⟩ := mem_rows.mp (hz.first_mem_rows h)
  have he := hz.nonconstant (p := realRow z) hn (.inl rfl)
  exact (h.initial_normalized hm hn hp hs hN).elim he.1 he.2

theorem initial_rows (hm : 3 ≤ m) (hn : 0 < ν) (hd : m ∣ ν) :
    (rows (initial m r ν)).Perm [ones (ν + ν), second ν] := by
  apply (List.perm_ext_iff_of_nodup (rows_nodup _) (by simp [ones_ne_second hn])).mpr
  intro x
  rw [List.mem_cons, List.mem_singleton]
  constructor
  · intro hx
    obtain ⟨⟨hp, hs, _⟩, hN⟩ := mem_rows.mp hx
    exact h.initial_normalized hm hn hp hs hN
  · rintro (rfl | rfl)
    · exact (h.initial_isCode hd).ones_mem_rows
    · exact second_mem_rows r (ModCode.mem_line _ _) (ones_mem_line_perp hd)

theorem initial_t (hm : 3 ≤ m) (hn : 0 < ν) (hd : m ∣ ν) :
    (initial m r ν).t = 2 := (h.initial_rows hm hn hd).length_eq

end Root

/-- The paper's parameters give the two-line start for every odd `r ≥ 3`,
without requiring a field of order `r`. -/
theorem starting_code (r : Nat) (hr : 3 ≤ r) (ho : r % 2 = 1) :
    let ν := r * r + 1
    let m := ν / 2
    m % 2 = 1 ∧ 3 ≤ m ∧ ν + ν = 4 * m ∧
      (initial m r ν).IsCode ∧ (initial m r ν).t = 2 := by
  let ν := r * r + 1
  let m := ν / 2
  have hs : (r * r) % 2 = 1 := by rw [Nat.mul_mod, ho]
  have hν : m + m = r * r + 1 := by unfold m ν; omega
  have hm := modulus_ge_three hr hν
  have h := root_of_square ho hν
  have hd : m ∣ ν := ⟨2, by unfold ν; omega⟩
  exact ⟨h.odd, hm, by omega, h.initial_isCode hd, h.initial_t hm (by omega) hd⟩

end FJ.Combinatorics.PartialHadamards.Paired
