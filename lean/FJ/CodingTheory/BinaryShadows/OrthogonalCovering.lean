import FJ.CodingTheory.BinaryShadows.Anticode
import FJ.CodingTheory.BinaryShadows.OrthogonalSplit
import FJ.CodingTheory.BinaryShadows.OrthogonalModels
import FJ.CodingTheory.BinaryShadows.OrthogonalRadius

/-!
Sharp covering radius bound for the dual of any reduced self-orthogonal code.
The defect measures the excess dimension of the dual over the code.
-/
namespace FJ.BinaryShadows

open Classical Rep4
noncomputable section

variable {n m : Nat} {C : Code n} {D : Code m}

private theorem ShorteningData.max_bound {x : Word n} (s : ShorteningData C x) :
    ∀ v, shortenedDual C x v → weight v ≤ n - 2 * weight x := by
  intro v hv
  have := s.maximum v hv
  omega

namespace SelfOrthogonal

/-- Sharp bound for every minimum-weight representative of a coset of the dual. -/
theorem coset_bound (h : SelfOrthogonal C)
    (red : ∀ c, C c → weight c ≠ 2) {x : Word n} (least : DualLeader C x) :
    22 * weight x + 3 * defect C ≤ 7 * n := by
  have s := h.shortening red least
  have ha := anticode_gram (shortenedDual_linear C x) s.max_bound
  rw [s.rank] at ha
  have := s.dimension
  have := s.length
  have := s.maximum _ (shortenedDual_linear C x).zero_mem
  have := h.two_mul_dim_add_defect
  omega

theorem covering (h : SelfOrthogonal C)
    (red : ∀ c, C c → weight c ≠ 2) (x : Word n) :
    ∃ v, perp C v ∧ 22 * weight (x ⊞ v) + 3 * defect C ≤ 7 * n := by
  obtain ⟨v, hv, least⟩ := exists_dual_leader C x
  exact ⟨v, hv, h.coset_bound red least⟩

theorem coveringRadius_bound (h : SelfOrthogonal C)
    (red : ∀ c, C c → weight c ≠ 2) :
    22 * coveringRadius (perp C) + 3 * defect C ≤ 7 * n := by
  obtain ⟨x, he, least⟩ := dual_farthest C
  rw [he]
  exact h.coset_bound red least

/-- Positive defect at equality forces a triangle in the shortening. -/
theorem repetition_of_eq (h : SelfOrthogonal C)
    (red : ∀ c, C c → weight c ≠ 2) {x : Word n} (least : DualLeader C x)
    (heq : 22 * weight x + 3 * defect C = 7 * n) (pos : 0 < defect C) :
    ∃ u, RepetitionBlock C u := by
  have s := h.shortening red least
  have hd := s.dimension
  have hl := s.length
  have hr := s.rank
  have hq := h.two_mul_dim_add_defect
  obtain ⟨i, j, k, hij, hik, hjk, hp, hq', ht⟩ :=
    anticode_triangle (shortenedDual_linear C x) s.max_bound (by omega) (by omega)
  exact h.lift_triangle least hij hik hjk hp hq' ht

private theorem peel (h : SelfOrthogonal C)
    (red : ∀ c, C c → weight c ≠ 2) {x : Word n} (least : DualLeader C x)
    (heq : 22 * weight x + 3 * defect C = 7 * n) (e : CodePerm C (withRep4 D)) :
    SelfOrthogonal D ∧ (∀ d, D d → weight d ≠ 2) ∧ DualLeader D (base (e.push x)) ∧
      22 * weight (base (e.push x)) + 3 * defect D = 7 * m ∧
      weight (last (e.push x)) = 1 := by
  have hd := withRep4_orthogonal_iff.mp (e.orthogonal h)
  have rd := withRep4_reduced_iff.mp (e.reduced red)
  obtain ⟨ld, le⟩ := (withRep4_leader_iff hd.linear _).mp ((e.leader_iff x).mp least)
  have hb := hd.coset_bound rd ld
  have hw := weight_parts (e.push x)
  rw [e.weight_push] at hw
  have hq := e.defect_eq h.linear
  rw [withRep4_defect hd] at hq
  have hn := e.length_eq
  exact ⟨hd, rd, ld, by omega, by omega⟩

/-- At each positive-defect step remove a repetition block. The residual
self-dual equality problem is the shorter Golay classification. -/
theorem covering_eq (h : SelfOrthogonal C)
    (red : ∀ c, C c → weight c ≠ 2) {x : Word n} (least : DualLeader C x)
    (heq : 22 * weight x + 3 * defect C = 7 * n) :
    ∃ (k b : Nat) (e : CodePerm C (GolayRepSum k b)), GolayRepCoset k b (e.push x) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h0 : defect C = 0
    · have sd := h.selfDual_of_defect_zero h0
      obtain ⟨⟨k, _, equiv⟩, hx⟩ :=
        leader_equality sd red (fun c hc => least c (h.sub hc)) (by omega)
      obtain ⟨e⟩ := equiv.exists_perm
      exact ⟨k, 0, e, (e.shadow_iff x).mp hx⟩
    · obtain ⟨u, hu⟩ := h.repetition_of_eq red least heq (by omega)
      obtain ⟨m, D, equiv⟩ := hu.split h.linear
      obtain ⟨e⟩ := equiv.exists_perm
      obtain ⟨hd, rd, ld, he, ht⟩ := h.peel red least heq e
      have hn := e.length_eq
      obtain ⟨k, b, d, hcos⟩ := ih m (by omega) hd rd ld he
      refine ⟨k, b + 1, e.trans d.appendRep4, ?_⟩
      change GolayRepCoset k b (base (d.appendRep4.push (e.push x))) ∧
        weight (last (d.appendRep4.push (e.push x))) % 2 = 1
      rw [CodePerm.base_appendRep4, CodePerm.last_appendRep4, ht]
      exact ⟨hcos, rfl⟩

theorem covering_eq_iff (h : SelfOrthogonal C)
    (red : ∀ c, C c → weight c ≠ 2) {x : Word n} (least : DualLeader C x) :
    22 * weight x + 3 * defect C = 7 * n ↔
      ∃ (k b : Nat) (e : CodePerm C (GolayRepSum k b)), GolayRepCoset k b (e.push x) := by
  constructor
  · exact h.covering_eq red least
  · rintro ⟨k, b, e, hx⟩
    have hw := (golayRepCoset_leader_iff hx).mp ((e.leader_iff x).mp least)
    rw [e.weight_push] at hw
    have hn := e.length_eq
    have hd := (e.defect_eq h.linear).trans (golayRepSum_defect k b)
    omega

end SelfOrthogonal

/-- In a fixed model every extremal leader is in the displayed coset,
independently of the coordinate permutation used to find the model. -/
theorem golayRepSum_extremal_iff {k b : Nat} {x : Word (22 * k + 4 * b)}
    (least : DualLeader (GolayRepSum k b) x) :
    22 * weight x + 3 * defect (GolayRepSum k b) = 7 * (22 * k + 4 * b) ↔
      GolayRepCoset k b x := by
  constructor
  · intro heq
    induction b with
    | zero =>
      have h := golaySum_selfDual k
      have hl : ∀ c, GolaySum k c → weight x ≤ weight (x ⊞ c) :=
        fun c hc => least c (h.selfOrthogonal.sub hc)
      rw [golayRepSum_defect] at heq
      exact (leader_equality h (golaySum_reduced k) hl (by omega)).2
    | succ b ih =>
      let e : CodePerm (GolayRepSum k (b + 1)) (withRep4 (GolayRepSum k b)) :=
        ⟨id, id, fun _ => rfl, fun _ => rfl, fun _ => Iff.rfl⟩
      obtain ⟨_, _, hl, he, ht⟩ :=
        (golayRepSum_orthogonal k (b+1)).peel (golayRepSum_reduced _ _) least heq e
      exact ⟨ih hl he, by change weight (last (e.push x)) % 2 = 1; rw [ht]⟩
  · intro hx
    have := (golayRepCoset_leader_iff hx).mp least
    rw [golayRepSum_defect]
    omega

theorem CodePerm.extremal_iff {k b : Nat} (e : CodePerm C (GolayRepSum k b))
    {x : Word n} (least : DualLeader C x) :
    22 * weight x + 3 * defect C = 7 * n ↔ GolayRepCoset k b (e.push x) := by
  have hc := e.symm.orthogonal (golayRepSum_orthogonal k b)
  rw [← golayRepSum_extremal_iff ((e.leader_iff x).mp least),
    e.weight_push, e.defect_eq hc.linear]
  have := e.length_eq
  omega

/-- All extremal mixtures attain the radius bound. The shadow has a
smaller minimum whenever there is a repetition block. -/
theorem equivalent_golayRepSum_properties {k b : Nat} (he : Equivalent C (GolayRepSum k b)) :
    n = 22 * k + 4 * b ∧ SelfOrthogonal C ∧ (∀ c, C c → weight c ≠ 2) ∧
      defect C = 2 * b ∧ coveringRadius (perp C) = 7 * k + b ∧
      (∀ x, Shadow C x → 7 * k ≤ weight x) ∧ (∃ x, Shadow C x ∧ weight x = 7 * k) := by
  obtain ⟨e⟩ := he.exists_perm
  have hn := e.length_eq
  have hc := e.symm.orthogonal (golayRepSum_orthogonal k b)
  have red := e.symm.reduced (golayRepSum_reduced k b)
  have hd := (e.defect_eq hc.linear).trans (golayRepSum_defect k b)
  refine ⟨hn, hc, red, hd, ?_, ?_, ?_⟩
  · obtain ⟨z, hz, hw⟩ := (golayRepCoset_min k b).2
    have lz := (golayRepCoset_leader_iff hz).mpr hw
    have lo := ((e.symm.leader_iff z).mp lz).weight_le_radius
    rw [e.symm.weight_push] at lo
    have hi := hc.coveringRadius_bound red
    omega
  · intro x hx
    have hh := (golayRepSum_shadow_min k b).1 _ ((e.shadow_iff x).mp hx)
    rwa [e.weight_push] at hh
  · obtain ⟨z, hz, hw⟩ := (golayRepSum_shadow_min k b).2
    exact ⟨_, (e.symm.shadow_iff z).mp hz, (e.symm.weight_push z).trans hw⟩

theorem golayRepSum_radius (k b : Nat) :
    coveringRadius (perp (GolayRepSum k b)) = 7 * k + b :=
  (equivalent_golayRepSum_properties (equivalent_refl (GolayRepSum k b))).2.2.2.2.1

namespace SelfOrthogonal

/-- The covering radius reaches the bound exactly for sums of shorter
Golay and length-four repetition codes, up to permutations. -/
theorem coveringRadius_eq_iff (h : SelfOrthogonal C)
    (red : ∀ c, C c → weight c ≠ 2) :
    22 * coveringRadius (perp C) + 3 * defect C = 7 * n ↔
      ∃ k b, Equivalent C (GolayRepSum k b) := by
  constructor
  · intro heq
    obtain ⟨x, he, least⟩ := dual_farthest C
    rw [he] at heq
    obtain ⟨k, b, e, _⟩ := h.covering_eq red least heq
    exact ⟨k, b, e.equivalent⟩
  · rintro ⟨k, b, e⟩
    obtain ⟨hn, _, _, hd, hr, _⟩ := equivalent_golayRepSum_properties e
    omega

/-- Any two extremal leaders belong to the same coset of the dual. -/
theorem covering_unique_farthest (h : SelfOrthogonal C)
    (red : ∀ c, C c → weight c ≠ 2) {x y : Word n}
    (lx : DualLeader C x) (ly : DualLeader C y)
    (hx : 22 * weight x + 3 * defect C = 7 * n)
    (hy : 22 * weight y + 3 * defect C = 7 * n) :
    perp C (x ⊞ y) := by
  obtain ⟨k, b, e, hcos⟩ := h.covering_eq red lx hx
  rw [e.perp_iff, e.push_add]
  exact (golayRepCoset_iff hcos _).mp ((e.extremal_iff ly).mp hy)

end SelfOrthogonal
end
end FJ.BinaryShadows
