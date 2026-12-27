import FJ.Combinatorics.PartialHadamards.TwentyBasic
import FJ.Combinatorics.PartialHadamards.AffineCode

/-!
# The ten residue checks and the two old lines

The initial code here is the paired construction itself. The check map
has two totals, two differences on each of three triples and two
differences of triple sums. We prove that its kernel is the code.
-/

namespace FJ.Combinatorics.PartialHadamards.Twenty

open FJ.Lattices.LongShadows

theorem initial_code : initial.IsCode :=
  params.root.isCode (Affine.ones_mem_full 5 [triples]) (params.ones_perp_full _)

theorem old_mem : old ∈ initial :=
  Paired.second_mem 3 (Affine.ones_mem_full 5 [triples]) (params.ones_perp_full _)

theorem old_row : old ∈ rows initial := by
  refine mem_rows.mpr ⟨⟨old_mem, ?_, .inl ?_⟩, ?_⟩
  · unfold IsSign
    decide
  · rw [old, Paired.sum_join]
    unfold negInt
    rw [sumFinInt_neg]
    omega
  · intro i hi
    rw [show i = 0 from Fin.ext hi]
    rfl

theorem old_dot (x : Row) : dotI old x =
    sumFinInt (Paired.left (ν := 10) x) - sumFinInt (Paired.right (ν := 10) x) := by
  rw [old, Paired.dot_split, Paired.left_join, Paired.right_join, dotI_ones_left,
    dotI_neg_left, dotI_ones_left]
  omega

theorem halves_zero {x : Row} (hb : sumFinInt x = 0) (ho : dotI old x = 0) :
    sumFinInt (Paired.left (ν := 10) x) = 0 ∧ sumFinInt (Paired.right (ν := 10) x) = 0 := by
  rw [Paired.sum_split (ν := 10)] at hb
  rw [old_dot] at ho
  omega

theorem line_sum (x : IntVec 10) (i : Fin 3) : triples.lineSum i x = block x i := by
  have he : ∀ i, triples.points i = [slot i 0, slot i 1, slot i 2] := by decide
  rw [Affine.Parallel.lineSum, he, block, sum3]
  simp only [List.map_cons, List.map_nil, sumListInt_cons, sumListInt_nil]
  omega

private theorem readU_total (x : Row) :
    (5 : Int) ∣ sumFinInt (Paired.readU (ν := 10) 3 x) ↔ 5 ∣ sumFinInt (u x) := by
  unfold Paired.readU subInt smulInt u
  rw [sumFinInt_sub, sumFinInt_mul_left, sumFinInt_sub, sumFinInt_mul_left]
  omega

private theorem readV_total (x : Row) :
    (5 : Int) ∣ sumFinInt (Paired.readV (ν := 10) 3 x) ↔ 5 ∣ sumFinInt (v x) := by
  unfold Paired.readV addInt smulInt v
  rw [sumFinInt_add, sumFinInt_mul_left, sumFinInt_sub, sumFinInt_mul_left]
  omega

private theorem readU_diff (x : Row) (i j : Fin 10) :
    (5 : Int) ∣ Paired.readU (ν := 10) 3 x i - Paired.readU (ν := 10) 3 x j ↔
      5 ∣ u x i - u x j := by
  simp only [u, Paired.readU, subInt, smulInt]
  omega

private theorem readV_diff (x : Row) (g h : Fin 3) :
    (5 : Int) ∣ triples.lineSum g (Paired.readV 3 x) - triples.lineSum h (Paired.readV 3 x) ↔
      5 ∣ block (v x) g - block (v x) h := by
  rw [line_sum, line_sum]
  simp only [block, Paired.readV, addInt, smulInt, v, sumFinInt_add, sumFinInt_sub,
    sumFinInt_mul_left]
  omega

/-- Kernel description with differences at arbitrary pairs of positions. -/
theorem mem_initial {x : Row} :
    x ∈ initial ↔ 5 ∣ sumFinInt (u x) ∧ 5 ∣ sumFinInt (v x) ∧
      (∀ g j k, 5 ∣ u x (slot g j) - u x (slot g k)) ∧
      (∀ g h, 5 ∣ block (v x) g - block (v x) h) := by
  rw [initial, Paired.mem_E, params.single_mem_iff, params.single_perp_iff]
  change ((5 : Int) ∣ _ ∧ ∀ i j, i.val ≠ 0 → j.val ≠ 0 → group i = group j →
    (5 : Int) ∣ Paired.readU (ν := 10) 3 x i - Paired.readU 3 x j) ∧
    ((5 : Int) ∣ _ ∧ ∀ g h, (5 : Int) ∣ triples.lineSum g (Paired.readV 3 x) -
      triples.lineSum h (Paired.readV 3 x)) ↔ _
  simp only [readU_total, readV_total, readU_diff, readV_diff]
  constructor
  · rintro ⟨⟨hu, h⟩, hv, hb⟩
    refine ⟨hu, hv, fun g j k => h _ _ ?_ ?_ ?_, hb⟩
    · simp [slot]
    · simp [slot]
    · rw [group_slot, group_slot]
  · rintro ⟨hu, hv, h, hb⟩
    refine ⟨⟨hu, ?_⟩, hv, hb⟩
    intro i j hi hj he
    have hh := h (group i) (offset i) (offset j)
    rwa [slot_group hi, he, slot_group hj] at hh

/-- The order of the ten checks is the order in Appendix C. -/
def rho (x : Row) : IntVec 10 := fun i =>
  if h : i.val < 6 then
    let g : Fin 3 := ⟨i.val / 2, by omega⟩
    u x (slot g ⟨i.val % 2 + 1, by omega⟩) - u x (slot g 0)
  else if h' : i.val < 8 then
    block (v x) ⟨i.val - 5, by omega⟩ - block (v x) 0
  else if i.val = 8 then sumFinInt (u x)
  else sumFinInt (v x)

theorem rho_kernel {x : Row} : x ∈ initial ↔ ∀ i, 5 ∣ rho x i := by
  rw [mem_initial]
  constructor
  · rintro ⟨hu, hv, h, hb⟩ i
    unfold rho
    split
    · exact h _ _ _
    · split
      · exact hb _ _
      · split <;> assumption
  · intro h
    have hu : ∀ g j, 5 ∣ u x (slot g j) - u x (slot g 0) := by
      intro g j
      rcases cases3 g with hg | hg | hg <;> rcases cases3 j with hj | hj | hj <;>
        subst g <;> subst j
      · simp
      · exact h 0
      · exact h 1
      · simp
      · exact h 2
      · exact h 3
      · simp
      · exact h 4
      · exact h 5
    have hv : ∀ g, 5 ∣ block (v x) g - block (v x) 0 := by
      intro g
      rcases cases3 g with hg | hg | hg <;> subst g
      · simp
      · exact h 6
      · exact h 7
    refine ⟨h 8, h 9, ?_, ?_⟩
    · intro g j k
      have := hu g j
      have := hu g k
      omega
    · intro g j
      have := hv g
      have := hv j
      omega

theorem u_constant {x : Row} (hx : x ∈ initial) (T : Mark) (g j k : Fin 3) :
    5 ∣ u x (pos T g j) - u x (pos T g k) :=
  (mem_initial.mp hx).2.2.1 _ _ _

/-- On a sum-zero vector, the triple constants determine the remaining
total. This form of the kernel test is useful for differences of signs. -/
theorem mem_initial_shift {x : Row} (T : Mark) (c : IntVec 3)
    (hs : sumFinInt x = 0) (hc : ∀ g j, 5 ∣ u x (pos T g j) - c g) :
    x ∈ initial ↔ 5 ∣ u x 0 + 3 * sumFinInt c ∧
      ∀ g h, 5 ∣ block (v x) g - block (v x) h := by
  have hblock : ∀ g, 5 ∣ block (u x) g - 3 * c g := by
    intro g
    rw [block_pos T, sum3]
    have := hc g 0
    have := hc g 1
    have := hc g 2
    omega
  have he : 5 ∣ sumFinInt (u x) - (u x 0 + 3 * sumFinInt c) := by
    rw [sum10, sum3, sum3]
    have := hblock 0
    have := hblock 1
    have := hblock 2
    omega
  have hconst : ∀ g j k, 5 ∣ u x (slot g j) - u x (slot g k) := by
    intro g j k
    have h₁ := hc g (j - T g)
    have h₂ := hc g (k - T g)
    rw [pos, show ∀ a b : Fin 3, a + (b - a) = b by decide] at h₁ h₂
    omega
  have := sum_uv x
  rw [mem_initial]
  constructor
  · rintro ⟨hu, _, _, hb⟩
    exact ⟨by omega, hb⟩
  · rintro ⟨hu, hb⟩
    exact ⟨by omega, by omega, hconst, hb⟩

theorem initial_rows {x : Row} : x ∈ rows initial ↔ x = ones 20 ∨ x = old := by
  constructor
  · intro hx
    by_cases h : x = ones 20
    · exact .inl h
    by_cases h' : x = old
    · exact .inr h'
    have hb := initial_code.rows_orth rfl (by decide) (by decide)
      hx initial_code.ones_mem_rows h
    rw [dotI_ones_right] at hb
    have ho := initial_code.rows_orth rfl (by decide) (by decide) old_row hx (Ne.symm h')
    have hz := (halves_zero hb ho).1
    obtain ⟨⟨hc, hs, _⟩, hn⟩ := mem_rows.mp hx
    let l := Paired.left (ν := 10) x
    have he : ∀ g j, l (slot g j) = l (slot g 0) := by
      intro g j
      have hh := (mem_initial.mp hc).2.2.1 g j 0
      have := hs ((slot g j).castAdd 10)
      have := hs ((slot g 0).castAdd 10)
      have := hs (Fin.natAdd 10 (slot g j))
      have := hs (Fin.natAdd 10 (slot g 0))
      simp only [u, l, Paired.left, Paired.right] at hh ⊢
      omega
    change sumFinInt l = 0 at hz
    have hzero : l 0 = 1 := hn _ rfl
    rw [sum10, hzero, sum3] at hz
    simp only [block, sum3, he] at hz
    omega
  · rintro (rfl | rfl)
    · exact initial_code.ones_mem_rows
    · exact old_row

theorem initial_t : initial.t = 2 := by
  have hn : ones 20 ≠ old := by
    intro he
    have hh : (1 : Int) = -1 := congrFun he 10
    omega
  have hp : (rows initial).Perm [ones 20, old] := by
    apply (List.perm_ext_iff_of_nodup (rows_nodup _) (by simp [hn])).mpr
    intro x
    simp only [initial_rows, List.mem_cons, List.not_mem_nil, or_false]
  exact hp.length_eq

end FJ.Combinatorics.PartialHadamards.Twenty
