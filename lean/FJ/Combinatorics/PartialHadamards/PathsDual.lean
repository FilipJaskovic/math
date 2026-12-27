import FJ.Combinatorics.PartialHadamards.CodeDuality
import FJ.Combinatorics.PartialHadamards.PathsNesting

/-!
# Duality and index

The index duality formula is valid without a parity or freeness assumption.
It specializes to the symmetric cost on self-dual codes.
-/

namespace FJ.Combinatorics.PartialHadamards.ModCode

open FJ.Lattices.LongShadows

variable {m n : Nat} {C D E F : ModCode m n}

theorem index_perp (C D : ModCode m n) (hm : 0 < m) :
    C.index D = D.perp.index C.perp := by
  have he := C.card_mul_card_inter_perp D.perp hm
  rw [D.perp_perp hm] at he
  apply Nat.eq_of_mul_eq_mul_right ((D.perp.inter C.perp).card_pos hm)
  apply Nat.eq_of_mul_eq_mul_right ((C.inter D).card_pos hm)
  rw [Nat.mul_right_comm, C.index_mul_card D hm, D.perp.index_mul_card C.perp hm]
  exact he

theorem index_symm (hm : 0 < m) (hE : E.IsSelfDual) (hF : F.IsSelfDual) :
    E.index F = F.index E := by
  rw [E.index_perp F hm, show E.perp = E from hE, show F.perp = F from hF]

theorem index_one_iff_eq (hm : 0 < m) (hE : E.IsSelfDual) (hF : F.IsSelfDual) :
    E.index F = 1 ↔ E = F := by
  constructor
  · intro h
    apply le_antisymm ((E.index_eq_one_iff F hm).mp h)
    exact (F.index_eq_one_iff E hm).mp ((index_symm hm hE hF).symm.trans h)
  · rintro rfl
    exact E.index_self hm

/-- Formula (adjoin): cost equals the size of the image of the prescribed module. -/
theorem index_extend (hm : 0 < m) (hE : E.IsSelfDual) (hc : C.IsIsotropic) :
    E.index (E.extend C) = C.index E := by
  rw [← E.index_inter (E.extend C) hm, inter_extend _ hc, E.index_inter _ hm,
    E.index_perp C.perp hm, C.perp_perp hm, show E.perp = E from hE]

theorem index_adjoin (hm : 0 < m) (hE : E.IsSelfDual) {x : IntVec n}
    (hx : (m : Int) ∣ dotI x x) : E.index (E.adjoin x) = E.order x :=
  index_extend hm hE (line_isIsotropic hx)

theorem index_split (hm : 0 < m) (hde : D.inter E ≤ C) (hcd : C ≤ D) :
    D.index E = C.index E * D.index C := by
  have he : C.inter E = D.inter E :=
    le_antisymm (fun hx => ⟨hcd hx.1, hx.2⟩) (fun hx => ⟨hde hx, hx.2⟩)
  rw [← C.index_inter E hm, he, Nat.mul_comm, index_mul_index hm hcd hde, D.index_inter _ hm]

/-- On a chain inside [E ∩ F, F], extension preserves every step index. -/
theorem index_extensions_of_inter_le (hm : 0 < m) (hE : E.IsSelfDual)
    (hd : D.IsIsotropic) (hde : D.inter E ≤ C) (hcd : C ≤ D) :
    (E.extend C).index (E.extend D) = D.index C := by
  have hi := index_telescope E hm hcd hd
  rw [index_extend hm hE hd, index_extend hm hE (IsIsotropic.of_le hd hcd),
    index_split hm hde hcd] at hi
  exact Nat.eq_of_mul_eq_mul_left (C.index_pos E hm) hi.symm

end FJ.Combinatorics.PartialHadamards.ModCode
