import FJ.Combinatorics.PartialHadamards.SeparationLift
import FJ.Combinatorics.PartialHadamards.OuterRows

/-!
# Perpendicular signs of a product

Local pairings test one position at a time. This gives the lift of any
perpendicular sign and the converse for signs coming from one position.
-/

namespace FJ.Combinatorics.PartialHadamards.OuterDesign

open FJ.Lattices.LongShadows

variable {p q u N c : Nat} {D : OuterDesign q u N} {δ x : IntVec (N*q)}
  {B : Fin N → ModCode p (q+1)} {f g : IntVec (q+1)}

private theorem perp_all {E : ModCode p (q+1)} (hs : sumFinInt f = 0)
    (hy : ∀ y, E.K y → IsSign y → dotI f y = 0) : ∀ y, IsRow E y → dotI f y = 0 := by
  intro y h
  rcases h.2.2 with he | rfl | rfl
  · exact hy y ⟨h.1, he, h.2.1.constParity⟩ h.2.1
  · rw [dotI_ones_right, hs]
  · rw [dotI_neg_right, dotI_ones_right, hs, Int.neg_zero]

namespace Valid

variable (hB : D.Valid δ B)
include hB

theorem lift_of_multiple (hx : IsSign x)
    (ho : ∀ y, IsRow (D.code δ B) y → dotI x y = 0) (hc : 0 < c)
    (hm : (D.code δ B).L (smulInt c x)) : Nonempty (D.Lift δ B x c) := by
  rw [hB.L_eq] at hm
  obtain ⟨F, hF, he⟩ := hm
  have hs : ∀ i, sumFinInt (F i) = 0 := fun i => (hF i).2.1
  refine ⟨⟨hB, hx, hc, F, hF, he, fun i => perp_all (hs i) ?_⟩⟩
  intro y hy hsign
  have hh := D.dot_combine_embed hB.sign i hs hy.2.1
  rw [he, dotI_smul_left, ho _ (hB.row_embed i hy hsign), Int.mul_zero] at hh
  exact (Int.mul_eq_zero.mp hh.symm).resolve_left (by have := hB.sizes.b_pos; omega)

/-- A universal lift scaled by the global width. -/
theorem lift (hx : IsSign x) (ho : ∀ y, IsRow (D.code δ B) y → dotI x y = 0) :
    Nonempty (D.Lift δ B x (N*q)) :=
  hB.lift_of_multiple hx ho hB.sizes.n_pos ((D.code δ B).multiple_mem_L hB.sizes.global_width x)

theorem local_sum_zero (i : Fin N) (ho : ∀ y, IsRow (B i) y → dotI f y = 0) :
    sumFinInt f = 0 :=
  (dotI_ones_right f).symm.trans (ho _ (mem_rows.mp (hB.localCode i).ones_mem_rows).1)

theorem embed_orth_iff (i : Fin N) (hf : sumFinInt f = 0) :
    (∀ y, IsRow (D.code δ B) y → dotI (D.embed δ i f) y = 0) ↔
      (∀ y, IsRow (B i) y → dotI f y = 0) := by
  constructor
  · intro h
    apply perp_all hf
    intro g hg hs
    have hh := h _ (hB.row_embed i hg hs)
    rw [D.dot_embed_self hB.sign i hf hg.2.1] at hh
    exact (Int.mul_eq_zero.mp hh).resolve_left (by have := hB.sizes.b_pos; omega)
  · intro h y hy
    obtain ⟨j, g, hg, hs, rfl⟩ := hB.row_iff.mp hy
    rw [D.dot_embed hB.sign i j hf hg.2.1]
    split
    · next he =>
      subst j
      rw [h g ⟨hg.1, hs, Or.inl hg.2.1⟩, Int.mul_zero]
    · rfl

/-- Each local sign has the required pairings globally. -/
theorem local_sign (hl : D.Local δ B x) :
    IsSign x ∧ ∀ y, IsRow (D.code δ B) y → dotI x y = 0 := by
  obtain ⟨i, f, hf, ho, rfl⟩ := hl
  exact ⟨D.embed_sign hB.sign i hf, (hB.embed_orth_iff i (hB.local_sum_zero i ho)).mpr ho⟩

/-- An embedded sign determines both its position and its orientation. -/
theorem local_unique {i j : Fin N} (hf : IsSign f)
    (ho : ∀ y, IsRow (B i) y → dotI f y = 0)
    (ho' : ∀ y, IsRow (B j) y → dotI g y = 0)
    (he : D.embed δ i f = D.embed δ j g) : i = j ∧ f = g := by
  have hsi := hB.local_sum_zero i ho
  have hsj := hB.local_sum_zero j ho'
  have hij : i = j := by
    apply Classical.byContradiction
    intro hn
    have h := D.dot_embed hB.sign i j hsi hsj
    rw [if_neg hn, ← he, (D.embed_sign hB.sign i hf).dot_self] at h
    have := hB.sizes.n_pos
    omega
  subst j
  exact ⟨rfl, D.embed_inj hB.sizes hB.sign i hsi hsj he⟩

/-- Separation turns the local description into an equivalence. -/
theorem local_iff (hs : D.Separates δ B) :
    D.Local δ B x ↔ IsSign x ∧ ∀ y, IsRow (D.code δ B) y → dotI x y = 0 :=
  ⟨hB.local_sign, fun h => hs _ h.1 h.2⟩

end Valid
end FJ.Combinatorics.PartialHadamards.OuterDesign
