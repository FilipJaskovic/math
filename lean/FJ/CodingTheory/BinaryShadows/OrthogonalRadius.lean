import FJ.CodingTheory.BinaryShadows.OrthogonalBasic

/-!
The covering radius of a nonempty binary code is the least radius of
balls about its words that cover the ambient space.
-/
namespace FJ.BinaryShadows

open Classical
noncomputable section

variable {n : Nat} {C : Code n}

private theorem radius_exists (C : Code n) (h : ∃ c, C c) :
    ∃ r : Nat, (∀ x, ∃ d, C d ∧ weight (x ⊞ d) ≤ r) ∧
      (∃ x, ∀ d, C d → r ≤ weight (x ⊞ d)) := by
  let covers := fun r => ∀ x, ∃ d, C d ∧ weight (x ⊞ d) ≤ r
  have hn : covers n := by
    obtain ⟨d, hd⟩ := h
    intro x
    refine ⟨d, hd, ?_⟩
    exact Nat.le_trans (size_mono (fun _ _ => trivial)) (Nat.le_of_eq size_all)
  have descend (r : Nat) (hr : covers r) :
      ∃ s, covers s ∧ ∃ x, ∀ d, C d → s ≤ weight (x ⊞ d) := by
    induction r with
    | zero => exact ⟨0, hr, zero n, fun _ _ => Nat.zero_le _⟩
    | succ r ih =>
      by_cases good : covers r
      · exact ih good
      refine ⟨r+1, hr, ?_⟩
      apply Classical.byContradiction
      intro no
      apply good
      intro x
      apply Classical.byContradiction
      intro bad
      exact no ⟨x, fun d hd => Nat.lt_of_not_ge fun le => bad ⟨d, hd, le⟩⟩
  exact descend n hn

/-- Covering radius, with the convention `n + 1` for the empty code. -/
def coveringRadius (C : Code n) : Nat :=
  if h : ∃ d, C d then Classical.choose (radius_exists C h) else n + 1

theorem coveringRadius_nonempty (h : ∃ d, C d) :
    (∀ x, ∃ d, C d ∧ weight (x ⊞ d) ≤ coveringRadius C) ∧
    (∃ x, ∀ d, C d → coveringRadius C ≤ weight (x ⊞ d)) := by
  unfold coveringRadius
  rw [dif_pos h]
  exact Classical.choose_spec (radius_exists C h)

theorem coveringRadius_le_iff (h : ∃ d, C d) {r : Nat} :
    coveringRadius C ≤ r ↔ ∀ x, ∃ d, C d ∧ weight (x ⊞ d) ≤ r := by
  obtain ⟨cover, ⟨x, hx⟩⟩ := coveringRadius_nonempty h
  constructor
  · intro le y
    obtain ⟨d, hd, hy⟩ := cover y
    exact ⟨d, hd, Nat.le_trans hy le⟩
  · intro all
    obtain ⟨d, hd, le⟩ := all x
    exact Nat.le_trans (hx d hd) le

/-- For a linear code the covering radius is attained at a coset leader. -/
theorem coveringRadius_spec (h : Linear C) :
    (∀ x, ∃ d, C d ∧ weight (x ⊞ d) ≤ coveringRadius C) ∧
    (∃ x, coveringRadius C = weight x ∧ ∀ d, C d → weight x ≤ weight (x ⊞ d)) := by
  obtain ⟨cover, ⟨x, hx⟩⟩ := coveringRadius_nonempty (C := C) ⟨_, h.zero_mem⟩
  obtain ⟨d, hd, le⟩ := cover x
  have he := Nat.le_antisymm (hx d hd) le
  refine ⟨cover, _, he, fun v hv => ?_⟩
  rw [← he, plus_assoc]
  exact hx _ (h.add_mem hd hv)

theorem DualLeader.weight_le_radius {x : Word n} (least : DualLeader C x) :
    weight x ≤ coveringRadius (perp C) := by
  obtain ⟨v, hv, le⟩ := (coveringRadius_spec (Linear.perp C)).1 x
  exact Nat.le_trans (least v hv) le

theorem dual_farthest (C : Code n) :
    ∃ x, coveringRadius (perp C) = weight x ∧ DualLeader C x :=
  (coveringRadius_spec (Linear.perp C)).2

end
end FJ.BinaryShadows
