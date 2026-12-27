import FJ.CodingTheory.BinaryShadows.Equality

/-!
Binary self-orthogonal codes. The shadow is one coset of the dual.
We keep track of the dimension of the quotient by the original code.
-/
namespace FJ.BinaryShadows

open Classical
noncomputable section

variable {n m : Nat} {C : Code n} {D : Code m}

structure SelfOrthogonal (C : Code n) : Prop extends Linear C where
  sub : ∀ ⦃x⦄, C x → perp C x

/-- Dimension of the quotient of the dual by a self-orthogonal code. -/
def defect (C : Code n) : Nat := n - 2 * dim C

theorem SelfDual.selfOrthogonal (h : SelfDual C) : SelfOrthogonal C :=
  ⟨h.linear, fun {x} => (h x).mp⟩

theorem SelfDual.defect_zero (h : SelfDual C) : defect C = 0 := by
  rw [defect, h.two_mul_dim, Nat.sub_self]

namespace SelfOrthogonal

theorem linear (h : SelfOrthogonal C) : Linear C := h.toLinear

theorem even (h : SelfOrthogonal C) {x : Word n} (hx : C x) : weight x % 2 = 0 := by
  have he := h.sub hx x hx
  simp [dot] at he
  unfold weight
  omega

theorem one_mem_perp (h : SelfOrthogonal C) : perp C (one n) := by
  intro c hc
  have he := h.even hc
  simp [dot, one, weight] at he ⊢
  omega

theorem two_mul_dim_le (h : SelfOrthogonal C) : 2 * dim C ≤ n := by
  have := dim_mono h.linear (Linear.perp C) (fun _ hx => h.sub hx)
  have := dim_add_dim_perp h.linear
  omega

theorem two_mul_dim_add_defect (h : SelfOrthogonal C) : 2 * dim C + defect C = n :=
  Nat.add_sub_of_le h.two_mul_dim_le

theorem selfDual_of_defect_zero (h : SelfOrthogonal C) (h0 : defect C = 0) : SelfDual C := by
  apply eq_of_sub_dim_eq h.linear (Linear.perp C) (fun _ hx => h.sub hx)
  have := h.two_mul_dim_add_defect
  have := dim_add_dim_perp h.linear
  omega

theorem defect_zero_iff (h : SelfOrthogonal C) : defect C = 0 ↔ SelfDual C :=
  ⟨h.selfDual_of_defect_zero, SelfDual.defect_zero⟩

theorem exists_shadow (h : SelfOrthogonal C) : ∃ x, Shadow C x := by
  apply extend_functional h.linear (fun c => decide (weight c / 2 % 2 = 1))
  intro x y hx hy
  have hp := weight_add_mod4 x y
  rw [h.sub hx y hy] at hp
  have h₁ := h.even hx
  have h₂ := h.even hy
  simp only [Bool.false_eq_true, ↓reduceIte] at hp
  cases ha : decide (weight x / 2 % 2 = 1) <;> cases hb : decide (weight y / 2 % 2 = 1) <;>
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at ha hb <;>
    (first | exact decide_eq_true (by omega) | exact decide_eq_false (by omega))

end SelfOrthogonal

theorem Shadow.add_perp {x v : Word n} (hx : Shadow C x) (hv : perp C v) :
    Shadow C (x ⊞ v) := by
  intro c hc
  rw [dot_add, hv c hc, hx c hc, Bool.xor_false]

theorem Shadow.diff {x y : Word n} (hx : Shadow C x) (hy : Shadow C y) :
    perp C (x ⊞ y) := by
  intro c hc
  rw [dot_add, hx c hc, hy c hc, Bool.xor_self]

/-- A minimum-weight representative of a coset of the dual. -/
def DualLeader (C : Code n) (x : Word n) : Prop :=
  ∀ v, perp C v → weight x ≤ weight (x ⊞ v)

theorem Shadow.minimum_iff {x : Word n} (hx : Shadow C x) :
    (∀ y, Shadow C y → weight x ≤ weight y) ↔ DualLeader C x := by
  constructor
  · intro hm v hv
    exact hm _ (hx.add_perp hv)
  · intro hm y hy
    simpa [← plus_assoc] using hm _ (hx.diff hy)

theorem exists_dual_leader (C : Code n) (x : Word n) :
    ∃ c, perp C c ∧ DualLeader C (x ⊞ c) := by
  have descend (c : Word n) (hc : perp C c) :
      ∃ v, perp C v ∧ DualLeader C (x ⊞ v) := by
    induction e : weight (x ⊞ c) using Nat.strongRecOn generalizing c with
    | ind w ih =>
      by_cases good : DualLeader C (x ⊞ c)
      · exact ⟨c, hc, good⟩
      have low : ∃ v, perp C v ∧ weight ((x ⊞ c) ⊞ v) < w := by
        apply Classical.byContradiction
        intro bad
        apply good
        intro v hv
        rw [e]
        exact Nat.le_of_not_gt fun lt => bad ⟨v, hv, lt⟩
      obtain ⟨v, hv, lt⟩ := low
      rw [plus_assoc] at lt
      exact ih _ lt _ ((Linear.perp C).add_mem hc hv) rfl
  exact descend _ (Linear.perp C).zero_mem

theorem SelfOrthogonal.minimum (h : SelfOrthogonal C) :
    ∃ x, Shadow C x ∧ ∀ y, Shadow C y → weight x ≤ weight y := by
  obtain ⟨x, hx⟩ := h.exists_shadow
  obtain ⟨v, hv, least⟩ := exists_dual_leader C x
  have hxv := hx.add_perp hv
  exact ⟨_, hxv, hxv.minimum_iff.mpr least⟩

end
end FJ.BinaryShadows
