import FJ.Combinatorics.PartialHadamards.PathsChoices

/-!
# Neighbor distance and its intervals

For any two codes the distance is the number of prime factors of the index,
with multiplicity. A third code lies on a shortest path precisely when it
is the extension from the first code of its intersection with the second.
-/

namespace FJ.Combinatorics.PartialHadamards.ModCode

open FJ.Lattices.LongShadows

variable {m n k l : Nat} {C D E F G B : ModCode m n}

/-- Covering inclusions of submodules are exactly those with simple quotient. -/
theorem prime_index_iff_cover (hm : 0 < m) (hcd : C ≤ D) :
    Prime (D.index C) ↔ C ≠ D ∧
      ∀ A : ModCode m n, C ≤ A → A ≤ D → A = C ∨ A = D := by
  constructor
  · intro hp
    constructor
    · intro he
      rw [he, D.index_self hm] at hp
      exact Nat.lt_irrefl _ hp.1
    · intro A hca had
      rcases hp.2 _ (index_dvd_of_le_left hm had C) with h | h
      · exact Or.inl (le_antisymm ((A.index_eq_one_iff C hm).mp h) hca)
      · have hi := index_mul_index hm had hca
        rw [h] at hi
        have h₁ := Nat.eq_of_mul_eq_mul_right (D.index_pos C hm)
          (hi.trans (Nat.one_mul _).symm)
        exact Or.inr (le_antisymm had ((D.index_eq_one_iff A hm).mp h₁))
  · rintro ⟨hne, hcover⟩
    have hgt := (D.index_gt_one_iff C hm).mpr fun h => hne (le_antisymm hcd h)
    obtain ⟨p, hp, hd⟩ := exists_prime_factor hgt
    obtain ⟨A, hca, had, he⟩ := exists_prime_step hm hcd hp hd
    rcases hcover A hca had with rfl | rfl
    · rw [index_self _ hm] at he
      exact False.elim (Nat.ne_of_gt hp.1 he.symm)
    · rwa [he]

/-- The factor-count bound is attained without dropping the all-ones condition. -/
theorem shortest_path (hm : 0 < m) (hE : E.IsCode) (hF : F.IsCode) :
    Path Neighbor E F (Ω (E.index F)) := by
  have hc : E.inter F ≤ F := E.inter_le_right _
  have hstart : E.extend (E.inter F) = E :=
    extend_of_le hE.isIsotropic (E.inter_le_left F)
  have hend : E.extend F = F := extend_of_selfDual E hF.selfDual
  have hi : F.index (E.inter F) = E.index F := by
    rw [inter_comm, F.index_inter E hm, index_symm hm hF.selfDual hE.selfDual]
  have h : Path Neighbor (E.extend (E.inter F)) (E.extend F) (Ω (F.index (E.inter F))) := by
    apply path_of_nested hm hc E.extend Neighbor
    intro A B ha hab hb hp
    have h₁ : ones n ∈ A := ha ⟨hE.ones_mem, hF.ones_mem⟩
    have hA : A.IsIsotropic := IsIsotropic.of_le hF.isIsotropic (le_trans hab hb)
    have hB : B.IsIsotropic := IsIsotropic.of_le hF.isIsotropic hb
    have hbe : B.inter E ≤ A := fun hx => ha ⟨hx.2, hb hx.1⟩
    exact ⟨extend_isCode hm hE.selfDual hA h₁, extend_isCode hm hE.selfDual hB (hab h₁),
      by rwa [index_extensions_of_inter_le hm hE.selfDual hB hbe hab]⟩
  rwa [hstart, hend, hi] at h

/-- Characterization of shortest length, including coincident endpoints. -/
theorem shortest_iff (hm : 0 < m) (hE : E.IsCode) (hF : F.IsCode) :
    (Path Neighbor E F k ∧ ∀ l, Path Neighbor E F l → k ≤ l) ↔
      k = Ω (E.index F) := by
  constructor
  · rintro ⟨h, hh⟩
    exact Nat.le_antisymm (hh _ (shortest_path hm hE hF)) (h.length_ge hm)
  · rintro rfl
    exact ⟨shortest_path hm hE hF, fun _ h => h.length_ge hm⟩

theorem omega_triangle (E G F : ModCode m n) (hm : 0 < m) :
    Ω (E.index F) ≤ Ω (E.index G) + Ω (G.index F) := by
  have he := E.index_pos G hm
  have hf := G.index_pos F hm
  rw [← omega_mul he hf]
  exact omega_le_of_dvd (Nat.mul_pos he hf) (index_triangle E G F hm)

/-- Equality in the distance triangle is equivalent to exact index multiplication. -/
theorem omega_triangle_eq_iff (E G F : ModCode m n) (hm : 0 < m) :
    Ω (E.index F) = Ω (E.index G) + Ω (G.index F) ↔
      E.index F = E.index G * G.index F := by
  have he := E.index_pos G hm
  have hf := G.index_pos F hm
  rw [← omega_mul he hf]
  exact ⟨eq_of_dvd_of_omega_eq (Nat.mul_pos he hf) (index_triangle E G F hm), congrArg Ω⟩

/-- Equality in the triangle forces the intermediate code to be recovered from
its intersection with the target. -/
theorem triangle_eq_iff_extend (hm : 0 < m) (hE : E.IsSelfDual)
    (hG : G.IsSelfDual) (hF : F.IsSelfDual) :
    E.index F = E.index G * G.index F ↔ G = E.extend (G.inter F) := by
  constructor
  · intro h
    have hdiv := index_dvd_of_le_right hm ((F.inter G).inter_le_right E) F
    have hmul := index_mul_index hm (F.inter_le_left G) ((F.inter G).inter_le_left E)
    rw [F.index_inter G hm, (F.inter G).index_inter E hm] at hmul
    rw [← hmul, index_symm hm hF hE, h, index_symm hm hG hF,
      Nat.mul_comm (E.index G), index_symm hm hE hG] at hdiv
    have hle := Nat.dvd_of_mul_dvd_mul_left (F.index_pos G hm) hdiv
    have he := Nat.dvd_antisymm hle (index_dvd_of_le_left hm (F.inter_le_right G) E)
    rw [inter_comm F G] at he
    exact (eq_extend_iff hm hE.isIsotropic hG (G.inter_le_left F)).mpr he
  · intro h
    have ht := index_telescope E hm (G.inter_le_right F) hF.isIsotropic
    rw [← h, extend_of_selfDual E hF] at ht
    exact ht

theorem common_le_of_triangle_eq (hm : 0 < m) (hE : E.IsSelfDual)
    (hG : G.IsSelfDual) (hF : F.IsSelfDual)
    (h : E.index F = E.index G * G.index F) : E.inter F ≤ G := by
  have he := (triangle_eq_iff_extend hm hE hG hF).mp h
  intro x hx
  rw [he]
  exact (G.inter F).le_add_right _
    ⟨hx.1, perp_antitone (G.inter_le_right F) (hF.mem_iff.mp hx.2)⟩

/-- The intermediate code splits as the sum of its two intersections. -/
theorem triangle_eq_iff_split (hm : 0 < m) (hE : E.IsSelfDual)
    (hG : G.IsSelfDual) (hF : F.IsSelfDual) :
    E.index F = E.index G * G.index F ↔
      G = (G.inter F).add (G.inter E) := by
  rw [triangle_eq_iff_extend hm hE hG hF]
  constructor
  · intro he
    have hc : (G.inter F).IsIsotropic := IsIsotropic.of_le hF.isIsotropic (G.inter_le_right F)
    have hi := inter_extend E hc
    rw [← he, inter_comm E G] at hi
    rw [hi]
    exact he
  · intro he
    have hc : G.inter F ≤ G := G.inter_le_left _
    have him : G.add E = (G.inter F).add E := by
      apply le_antisymm
      · refine add_le ?_ ((G.inter F).le_add_right E)
        intro x hx
        rw [he] at hx
        exact add_le ((G.inter F).le_add_left _)
          (le_trans (G.inter_le_right E) ((G.inter F).le_add_right _)) hx
      · exact add_le (le_trans hc (G.le_add_left _)) (G.le_add_right _)
    apply (eq_extend_iff hm hE.isIsotropic hG hc).mpr
    rw [← G.index_add E hm, him, index_add _ _ hm]

/-- The order on the distance interval is inclusion of the intersections
with F. This identifies the order on all prefixes of shortest paths. -/
theorem interval_step_iff (hm : 0 < m) (hE : E.IsSelfDual) (hF : F.IsSelfDual)
    (hB : B.IsSelfDual) (hG : G.IsSelfDual)
    (hb : E.index F = E.index B * B.index F)
    (hg : E.index F = E.index G * G.index F) :
    E.index G = E.index B * B.index G ↔ B.inter F ≤ G.inter F := by
  constructor
  · intro h
    rw [h, Nat.mul_assoc] at hg
    have he := Nat.eq_of_mul_eq_mul_left (E.index_pos B hm) (hb.symm.trans hg)
    have hle : B.inter F ≤ G := common_le_of_triangle_eq hm hB hG hF he
    exact fun _ hx => ⟨hle hx, hx.2⟩
  · intro h
    have hgi : (G.inter F).IsIsotropic := IsIsotropic.of_le hF.isIsotropic (G.inter_le_right F)
    have he := index_telescope E hm h hgi
    have heb := (triangle_eq_iff_extend hm hE hB hF).mp hb
    have heg := (triangle_eq_iff_extend hm hE hG hF).mp hg
    rwa [← heb, ← heg] at he

/-- Recognition by two shortest paths through G. -/
theorem lies_on_shortest_iff (hm : 0 < m) (hE : E.IsCode) (hG : G.IsCode) (hF : F.IsCode) :
    (∃ i j, Path Neighbor E G i ∧ Path Neighbor G F j ∧ i + j = Ω (E.index F)) ↔
      G = E.extend (G.inter F) := by
  rw [← triangle_eq_iff_extend hm hE.selfDual hG.selfDual hF.selfDual,
    ← omega_triangle_eq_iff _ _ _ hm]
  constructor
  · rintro ⟨i, j, h₁, h₂, he⟩
    have := h₁.length_ge hm
    have := h₂.length_ge hm
    have := omega_triangle E G F hm
    omega
  · intro he
    exact ⟨_, _, shortest_path hm hE hG, shortest_path hm hG hF, he.symm⟩

end FJ.Combinatorics.PartialHadamards.ModCode
