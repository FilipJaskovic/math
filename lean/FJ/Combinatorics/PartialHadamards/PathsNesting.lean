import FJ.Combinatorics.PartialHadamards.PathsFactors

/-!
# Nested isotropic extensions

For C ≤ D isotropic, the two extensions have an explicit intersection.
Their indices telescope, and an extension containing a prescribed C has the
smallest possible image modulo the starting module exactly when it is E(C).
-/

namespace FJ.Combinatorics.PartialHadamards.ModCode

open FJ.Lattices.LongShadows

variable {m n : Nat} {C D E F : ModCode m n}

theorem extend_le_perp (E : ModCode m n) (hc : C.IsIsotropic) :
    E.extend C ≤ C.perp :=
  add_le hc (E.inter_le_right _)

theorem extend_of_le (hE : E.IsIsotropic) (hc : C ≤ E) : E.extend C = E := by
  apply le_antisymm (add_le hc (E.inter_le_left _))
  exact fun hx => C.le_add_right _ ⟨hx, perp_antitone hc (hE hx)⟩

theorem extend_of_selfDual (E : ModCode m n) (hF : F.IsSelfDual) :
    E.extend F = F :=
  le_antisymm (fun hx => hF.mem_iff.mpr (extend_le_perp E hF.isIsotropic hx)) (E.le_extend _)

theorem inter_extend (E : ModCode m n) (hc : C.IsIsotropic) :
    E.inter (E.extend C) = E.inter C.perp :=
  le_antisymm (fun hx => ⟨hx.1, extend_le_perp E hc hx.2⟩)
    (fun hx => ⟨hx.1, C.le_add_right _ hx⟩)

theorem inter_extend_perp (E : ModCode m n) (hcd : C ≤ D) (hd : D.IsIsotropic) :
    (E.extend C).inter D.perp = C.add (E.inter D.perp) := by
  apply le_antisymm
  · rintro _ ⟨⟨a, ha, b, hb, rfl⟩, hp⟩
    refine ⟨a, ha, b, ⟨hb.1, ?_⟩, rfl⟩
    have hh : subInt (addInt a b) a ∈ D.perp := D.perp.sub_mem hp (hd (hcd ha))
    rwa [show subInt (addInt a b) a = b by funext i; simp only [addInt, subInt]; omega] at hh
  · rintro _ ⟨a, ha, b, hb, rfl⟩
    exact ⟨⟨a, ha, b, ⟨hb.1, perp_antitone hcd hb.2⟩, rfl⟩,
      D.perp.add_mem (hd (hcd ha)) hb.2⟩

/-- The extension operation is consistent under successive enlargements. -/
theorem extend_extend (E : ModCode m n) (hcd : C ≤ D) (hd : D.IsIsotropic) :
    (E.extend C).extend D = E.extend D := by
  rw [extend, inter_extend_perp E hcd hd]
  apply le_antisymm
  · exact add_le (E.le_extend _) (add_le (le_trans hcd (E.le_extend _)) (D.le_add_right _))
  · exact add_le (D.le_add_left _) (le_trans (C.le_add_right _) (D.le_add_right _))

theorem inter_extensions (E : ModCode m n) (hcd : C ≤ D) (hd : D.IsIsotropic) :
    (E.extend C).inter (E.extend D) = C.add (E.inter D.perp) := by
  rw [← extend_extend E hcd hd, inter_extend _ hd, inter_extend_perp E hcd hd]

/-- Recover C as the intersection with the target whenever C lies in [E ∩ F, F]. -/
theorem extend_inter_target (hc : E.inter F ≤ C) (hcf : C ≤ F) :
    (E.extend C).inter F = C := by
  apply le_antisymm
  · rintro _ ⟨⟨a, ha, b, hb, rfl⟩, hf⟩
    refine C.add_mem ha (hc ⟨hb.1, ?_⟩)
    have hh := F.sub_mem hf (hcf ha)
    rwa [show subInt (addInt a b) a = b by funext i; simp only [addInt, subInt]; omega] at hh
  · exact fun hx => ⟨E.le_extend C hx, hcf hx⟩

/-- Modulo the initial code the extension has the same image as C. -/
theorem extend_add (E C : ModCode m n) : (E.extend C).add E = C.add E :=
  le_antisymm (add_le (add_le (C.le_add_left _) (le_trans
    (E.inter_le_left _) (C.le_add_right _))) (C.le_add_right _))
    (add_le (le_trans (E.le_extend C) ((E.extend C).le_add_left _))
      ((E.extend C).le_add_right _))

theorem index_extend_left (E C : ModCode m n) (hm : 0 < m) :
    (E.extend C).index E = C.index E := by
  rw [← (E.extend C).index_add E hm, E.extend_add C, C.index_add E hm]

theorem index_adjoin_left (E : ModCode m n) (hm : 0 < m) (x : IntVec n) :
    (E.adjoin x).index E = E.order x := E.index_extend_left _ hm

/-- The index of a nested change is the index of the corresponding orthogonal kernels. -/
theorem index_extensions (E : ModCode m n) (hm : 0 < m) (hcd : C ≤ D)
    (hd : D.IsIsotropic) :
    (E.extend C).index (E.extend D) = (E.inter C.perp).index (E.inter D.perp) := by
  have he : (E.extend C).add (E.extend D) = (E.inter C.perp).add (E.extend D) := by
    apply le_antisymm
    · exact add_le (add_le (le_trans hcd (le_trans (E.le_extend D)
        ((E.inter C.perp).le_add_right _))) ((E.inter C.perp).le_add_left _))
        ((E.inter C.perp).le_add_right _)
    · exact add_le (le_trans (C.le_add_right _) ((E.extend C).le_add_left _))
        ((E.extend C).le_add_right _)
  have hi : (E.inter C.perp).inter (E.extend D) = E.inter D.perp :=
    le_antisymm (fun hx => ⟨hx.1.1, extend_le_perp E hd hx.2⟩)
      (fun hx => ⟨⟨hx.1, perp_antitone hcd hx.2⟩, D.le_add_right _ hx⟩)
  rw [← (E.extend C).index_add (E.extend D) hm, he, index_add _ _ hm,
    ← index_inter _ _ hm, hi]

/-- Along nested isotropic extensions the triangle inequality is an equality. -/
theorem index_telescope (E : ModCode m n) (hm : 0 < m) (hcd : C ≤ D)
    (hd : D.IsIsotropic) :
    E.index (E.extend D) = E.index (E.extend C) * (E.extend C).index (E.extend D) := by
  have hc : C.IsIsotropic := IsIsotropic.of_le hd hcd
  have hle : E.inter D.perp ≤ E.inter C.perp := fun hx => ⟨hx.1, perp_antitone hcd hx.2⟩
  rw [index_extensions E hm hcd hd, ← E.index_inter (E.extend D) hm, inter_extend _ hd,
    ← E.index_inter (E.extend C) hm, inter_extend _ hc, index_mul_index hm (E.inter_le_left _) hle]

/-- The only self-dual extension of C having minimal image modulo E is E(C). -/
theorem eq_extend_iff (hm : 0 < m) (hE : E.IsIsotropic) (hF : F.IsSelfDual) (hc : C ≤ F) :
    F = E.extend C ↔ F.index E = C.index E := by
  constructor
  · intro h
    rw [h, index_extend_left _ _ hm]
  · intro h
    have him := index_eq_of_le_left hm hc h.symm
    have hle : F ≤ C.add E := by rw [him]; exact F.le_add_left _
    apply le_antisymm
    · intro x hx
      obtain ⟨a, ha, b, hb, he⟩ := hle hx
      subst x
      have hb' := F.sub_mem hx (hc ha)
      rw [show subInt (addInt a b) a = b by funext i; simp only [addInt, subInt]; omega] at hb'
      exact ⟨a, ha, b, ⟨hb, perp_antitone hc (hF.mem_iff.mp hb')⟩, rfl⟩
    · apply add_le hc
      intro x hx
      apply hF.mem_iff.mpr
      have hxp : x ∈ (C.add E).perp := by
        rw [perp_add]
        exact ⟨hx.2, hE hx.1⟩
      intro y hy
      exact hxp (hle hy)

/-- A new vector at prime index forces the whole extension. -/
theorem eq_extend_of_prime (hm : 0 < m) (hE : E.IsIsotropic) (hF : F.IsSelfDual)
    (hp : Prime (F.index E)) (hc : C ≤ F) (hn : ¬ C ≤ E) :
    F = E.extend C := by
  apply (eq_extend_iff hm hE hF hc).mpr
  exact ((hp.2 _ (index_dvd_of_le_left hm hc E)).resolve_left
    (fun h => hn ((C.index_eq_one_iff E hm).mp h))).symm

theorem eq_adjoin_of_prime (hm : 0 < m) (hE : E.IsIsotropic) (hF : F.IsSelfDual)
    (hp : Prime (F.index E)) {x : IntVec n} (hx : x ∈ F) (hn : x ∉ E) :
    F = E.adjoin x :=
  eq_extend_of_prime hm hE hF hp (line_le hx) (fun h => hn (h (mem_line _ _)))

end FJ.Combinatorics.PartialHadamards.ModCode
