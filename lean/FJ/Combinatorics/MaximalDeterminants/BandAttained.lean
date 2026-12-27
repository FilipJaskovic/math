import FJ.Combinatorics.MaximalDeterminants.LeadingBand

/-! All four entry-change values occur at every Hadamard order in range. -/

namespace FJ.MaxDet.Band

variable {α β : Type} {I : List α} {J : List β} {H : Matrix α β}
  {n : Rat} {i k : α} {j l : β}

theorem distinct_two (d : I.Nodup) (p : 2 ≤ I.length) :
    ∃ i ∈ I, ∃ k ∈ I, i ≠ k := by
  match I with
  | [] => simp at p
  | [_] => simp at p
  | i::k::T =>
    simp at d
    exact ⟨i,by simp,k,by simp,d.1.1⟩

variable [DecidableEq α]

theorem opposite_columns (h : Hadamard I J H) (hi : i ∈ I) (hk : k ∈ I) (t : i ≠ k)
    (hj : j ∈ J) : ∃ l ∈ J, H i j*H k l*H k j*H i l = -1 := by
  have a := (h.1 i hi j hj).mul (h.1 k hk j hj)
  have f := h.2 i hi k hk
  rw [gram_at,dot,δ_zero t,Rat.mul_zero] at f
  apply Classical.byContradiction
  intro u
  have b (l : β) (hl : l ∈ J) : H i l * H k l = H i j * H k j := by
    have e : H i j * H k l * H k j * H i l ≠ -1 := fun v => u ⟨l,hl,v⟩
    have z := (h.1 i hi l hl).mul (h.1 k hk l hl)
    rcases a with a|a <;> rcases z with z|z <;> grind
  rw [total_congr b,total_const] at f
  exact a.nz ((Rat.mul_eq_zero.mp f).resolve_left
    (Rat.ne_of_gt (Rat.natCast_pos.mpr (List.length_pos_of_mem hj))))

omit [DecidableEq α] in
theorem Shape.same_signs (g : Shape I J H n) {A : Matrix α β} (h : Signs A I J) :
    Shape I J A n := { g with signs := h }

variable [DecidableEq β]

def Occurs (I : List α) (J : List β) (x : Rat) :=
  ∃ A : Matrix α β, Signs A I J ∧ AtValue I J A x

theorem attained (g : Shape I J H n) (h : Hadamard I J H) :
    Occurs I J 1 ∧ Occurs I J (lone n) ∧ Occurs I J (minorPair n) ∧ Occurs I J (endpoint n) := by
  have p := g.width
  obtain ⟨i,hi,k,hk,t⟩ := distinct_two g.rows (by rw [g.equal]; omega)
  obtain ⟨j,hj,b,hb,u⟩ := distinct_two g.cols (by omega)
  obtain ⟨l,hl,e⟩ := opposite_columns h hi hk t hj
  have s := g.signs.flipped i j
  refine ⟨⟨H,h.1,relative_value g h (by rw [Rat.mul_one])⟩,
    ⟨_,s,relative_value (g.same_signs s) h ?_⟩,
    ⟨_,s.flipped k l,relative_value (g.same_signs (s.flipped k l)) h ?_⟩,
    ⟨_,s.flipped i b,relative_value (g.same_signs (s.flipped i b)) h ?_⟩⟩
  · rw [h.flip_one g.rows g.cols g.equal hi hj,g.size]; rfl
  · rw [h.flip_two g.rows g.cols g.equal hi hk hj hl (by grind),e,g.size,minorPair]; grind
  have y := ((g.signs i hi j hj).mul (g.signs i hi b hb)).square
  rw [h.flip_two g.rows g.cols g.equal hi hi hj hb (by grind),g.size,endpoint,
    show H i j * H i b * H i j * H i b = 1 by grind]; grind

theorem fourth_exists (g : Shape I J H n) :
    Occurs I J (matchingValue n (J.length/4)) ↔
      ∃ A : Matrix α β, Signs A I J ∧ PairForm I J A n := by
  constructor
  · rintro ⟨A,s,t⟩; exact ⟨A,s,(g.same_signs s).fourth_iff.mp t⟩
  rintro ⟨A,s,t⟩; exact ⟨A,s,(g.same_signs s).fourth_iff.mpr t⟩

end FJ.MaxDet.Band
