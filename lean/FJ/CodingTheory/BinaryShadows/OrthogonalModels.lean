import FJ.CodingTheory.BinaryShadows.OrthogonalSum

/-!
The parameters and distinguished cosets of the mixed direct sums.
-/
namespace FJ.BinaryShadows

open Classical Rep4
noncomputable section

theorem golayRepSum_orthogonal (k b : Nat) : SelfOrthogonal (GolayRepSum k b) := by
  induction b with
  | zero => exact (golaySum_selfDual k).selfOrthogonal
  | succ b ih => exact withRep4_orthogonal_iff.mpr ih

theorem golayRepSum_reduced (k b : Nat) : ∀ c, GolayRepSum k b c → weight c ≠ 2 := by
  induction b with
  | zero => exact golaySum_reduced k
  | succ b ih => exact withRep4_reduced_iff.mpr ih

theorem golayRepSum_defect (k b : Nat) : defect (GolayRepSum k b) = 2 * b := by
  induction b with
  | zero => exact (golaySum_selfDual k).defect_zero
  | succ b ih =>
    rw [GolayRepSum, withRep4_defect (golayRepSum_orthogonal k b), ih]
    omega

theorem golayRepSum_dim (k b : Nat) : dim (GolayRepSum k b) = 11 * k + b := by
  have := (golayRepSum_orthogonal k b).two_mul_dim_add_defect
  rw [golayRepSum_defect] at this
  omega

/-- The shadow on a repetition block has minimum zero. -/
theorem golayRepSum_shadow_min (k b : Nat) :
    (∀ x, Shadow (GolayRepSum k b) x → 7 * k ≤ weight x) ∧
    (∃ x, Shadow (GolayRepSum k b) x ∧ weight x = 7 * k) := by
  induction b with
  | zero => exact golaySum_shadow_min k
  | succ b ih =>
    have h := (golayRepSum_orthogonal k b).linear
    constructor
    · intro x hx
      obtain ⟨hv, _⟩ := (withRep4_shadow_iff h x).mp hx
      have := ih.1 _ hv
      rw [weight_parts]
      omega
    · obtain ⟨v, hv, hw⟩ := ih.2
      refine ⟨join v (zero 4), (withRep4_shadow_iff h _).mpr ?_, by simp [hw]⟩
      simp [hv]

theorem golayRepCoset_min (k b : Nat) :
    (∀ x, GolayRepCoset k b x → 7 * k + b ≤ weight x) ∧
    (∃ x, GolayRepCoset k b x ∧ weight x = 7 * k + b) := by
  induction b with
  | zero => exact golaySum_shadow_min k
  | succ b ih =>
    constructor
    · intro x hx
      rw [GolayRepCoset] at hx
      have := ih.1 _ hx.1
      have := hx.2
      rw [weight_parts]
      omega
    · obtain ⟨v, hv, hw⟩ := ih.2
      refine ⟨join v (unit 0), ?_, by simp [hw, weight_unit, Nat.add_assoc]⟩
      simp [GolayRepCoset, weight_unit, hv]

/-- The distinguished representatives form exactly one coset of the dual. -/
theorem golayRepCoset_iff {k b : Nat} {x : Word (22 * k + 4 * b)}
    (hx : GolayRepCoset k b x) (y : Word (22 * k + 4 * b)) :
    GolayRepCoset k b y ↔ perp (GolayRepSum k b) (x ⊞ y) := by
  induction b with
  | zero =>
    change Shadow (GolaySum k) x at hx
    constructor
    · exact fun hy => hx.diff hy
    · intro hp
      change Shadow (GolaySum k) y
      simpa only [← plus_assoc, plus_self, zero_plus] using hx.add_perp hp
  | succ b ih =>
    rw [GolayRepCoset] at hx
    rw [GolayRepCoset, GolayRepSum, withRep4_perp_iff (golayRepSum_orthogonal k b).linear,
      Rep4.perp_iff]
    change (GolayRepCoset k b (base y) ∧ weight (last y) % 2 = 1) ↔
      (perp (GolayRepSum k b) (base x ⊞ base y) ∧ weight (last x ⊞ last y) % 2 = 0)
    rw [ih hx.1 (base y), weight_add_mod2]
    have := hx.2
    exact and_congr_right fun _ => by omega

theorem golayRepCoset_leader_iff {k b : Nat} {x : Word (22 * k + 4 * b)}
    (hx : GolayRepCoset k b x) :
    DualLeader (GolayRepSum k b) x ↔ weight x = 7 * k + b := by
  constructor
  · intro least
    have := (golayRepCoset_min k b).1 _ hx
    obtain ⟨z, hz, hw⟩ := (golayRepCoset_min k b).2
    have hl := least _ ((golayRepCoset_iff hx z).mp hz)
    rw [← plus_assoc, plus_self, zero_plus] at hl
    omega
  · intro hw v hv
    have hz : GolayRepCoset k b (x ⊞ v) :=
      (golayRepCoset_iff hx _).mpr (by rwa [← plus_assoc, plus_self, zero_plus])
    rw [hw]
    exact (golayRepCoset_min k b).1 _ hz

end
end FJ.BinaryShadows
