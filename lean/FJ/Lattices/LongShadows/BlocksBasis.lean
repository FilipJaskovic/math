import FJ.Lattices.LongShadows.FramesParts
import FJ.Lattices.LongShadows.LayerIsometry

/-!
# The orthonormal basis and all negative masks

The first-layer frame specifies the parts by their Hamming words and
supplies integrality in each block. Here we give the explicit coordinate
isomorphism on the rational span of the lifts. We also check that the
negative masks run through the entire direct sum of Hamming codes.
-/

namespace FJ.Lattices.LongShadows.IntLattice.HammingFrame

open Frames

variable {n k : Nat} {L : IntLattice n} {a b w : IntVec n}
  (H : L.HammingFrame a b w k)

/-- Linear combination of the seven axes in each block. -/
def vector (c : Fin k → Fin 7 → Rat) : RatVec n :=
  total fun i => total fun g => smulRat (c i g) (H.v i g)

theorem vector_mem (c : Fin k → Fin 7 → Rat) : L.U w (H.vector c) := by
  apply (L.isSubspace_U w).fin_sum_mem
  intro i
  apply (L.isSubspace_U w).fin_sum_mem
  intro g
  exact (L.isSubspace_U w).smul_mem _ (H.mem i g)

theorem vector_coordinate (c : Fin k → Fin 7 → Rat) (i : Fin k) (g : Fin 7) :
    L.dotQ (H.v i g) (H.vector c) = c i g := by
  rw [vector, dot_total]
  apply Eq.trans _ (sumFinRat_single_eq i fun j => c j g)
  apply sumFinRat_congr
  intro j
  rw [dot_total]
  apply Eq.trans _ (sumFinRat_single_eq g (fun h => if i = j then c j h else 0))
  apply sumFinRat_congr
  intro h
  rw [L.dotQ_smul_right, H.orth]
  by_cases hi : i = j <;> by_cases hg : g = h <;> simp [hi, hg]

private theorem vector_mask (s : Fin k → Fin 7 → Bool) :
    H.vector (fun i g => if s i g then 1 else 0) = total fun i => mask (H.v i) (s i) := by
  funext r
  apply sumFinRat_congr
  intro i
  apply sumFinRat_congr
  intro g
  cases h : s i g <;> simp [smulRat, h]

private theorem vector_exists {y : RatVec n} (hy : L.U w y) :
    ∃ c, H.vector c = y := by
  let V : RatSubspace n := fun x => ∃ c, H.vector c = x
  have hV : IsRatSubspace V := by
    constructor
    · refine ⟨fun _ _ => 0, ?_⟩
      funext r
      apply sumFinRat_zero
      intro i
      apply sumFinRat_zero
      intro g
      exact Rat.zero_mul _
    · rintro _ _ ⟨c, rfl⟩ ⟨d, rfl⟩
      refine ⟨fun i g => c i g + d i g, ?_⟩
      funext r
      simp only [vector, total, smulRat, addRat, Rat.add_mul, sumFinRat_add]
    · rintro t _ ⟨c, rfl⟩
      refine ⟨fun i g => t * c i g, ?_⟩
      funext r
      simp only [vector, total, smulRat, Rat.mul_assoc, sumFinRat_mul_left]
  apply L.U_of_parts hV _ hy
  intro p hp
  obtain ⟨s, _, h⟩ := H.part p hp
  exact ⟨_, (H.vector_mask s).trans h.symm⟩

/-- The axes form a basis of the shortest-lift span, with inverse given
by inner products. -/
theorem basis (c : Fin k → Fin 7 → Rat) (y : RatVec n) :
    H.vector c = y ↔ L.U w y ∧ ∀ i g, L.dotQ (H.v i g) y = c i g := by
  constructor
  · rintro rfl
    exact ⟨H.vector_mem c, H.vector_coordinate c⟩
  · rintro ⟨hy, hc⟩
    obtain ⟨d, rfl⟩ := H.vector_exists hy
    have he : c = d := funext fun i => funext fun g =>
      (hc i g).symm.trans (H.vector_coordinate d i g)
    rw [he]

theorem all_ones : H.vector (fun _ _ => 1) = ofInt w :=
  (H.basis _ _).mpr ⟨L.U_self w, H.dot_w⟩

/-- Signs of a lift described by a binary mask. -/
def Signs (x : IntVec n) (s : Fin k → Fin 7 → Bool) : Prop :=
  ∀ i g, L.dotQ (H.v i g) (ofInt x) = if s i g then -1 else 1

private theorem signs_of_bits {p : IntVec n} {s : Fin k → Fin 7 → Bool}
    (hp : ofInt p = total fun i => mask (H.v i) (s i)) :
    H.Signs (subInt w (smulInt 2 p)) s := by
  intro i g
  rw [ofInt_sub, ofInt_smul, L.dotQ_sub_right, L.dotQ_smul_right, H.dot_w, hp,
    ← H.vector_mask s, H.vector_coordinate]
  cases s i g <;> grind

/-- Every lift has sign coordinates with one Hamming word per block. -/
theorem negative_masks {x : IntVec n} (hx : x ∈ L.shortestLifts w) :
    ∃ s, H.Signs x s ∧ ∀ i, Hamming (s i) := by
  obtain ⟨⟨p, rfl⟩, hn⟩ := L.mem_shortestLifts.mp hx
  obtain ⟨s, hs, hp⟩ := H.part p (L.part_to_lift_iff.mpr hn)
  exact ⟨s, H.signs_of_bits hp, hs⟩

private theorem masks_part {p : IntVec n} {s : Fin k → Fin 7 → Bool}
    (hp : ofInt p = total fun i => mask (H.v i) (s i)) : L.IsPart w p := by
  have hd : ∀ i g, L.dotQ (H.v i g) (ofInt p) = if s i g then 1 else 0 := by
    intro i g
    rw [hp, ← H.vector_mask s, H.vector_coordinate]
  have he : L.dotQ (ofInt p) (ofInt w) = L.dotQ (ofInt p) (ofInt p) := by
    rw [hp, total_dot, total_dot]
    apply sumFinRat_congr
    intro i
    rw [mask_dot, mask_dot, ← hp]
    apply sumFinRat_congr
    intro g
    rw [H.dot_w, hd]
    cases s i g <;> rfl
  rw [L.dotQ_ofInt, L.dotQ_ofInt, L.dotI_comm p w] at he
  exact Rat.intCast_inj.mp he

/-- Every choice of Hamming words occurs. Conversely, no other mask
can give the signs of a shortest lift. -/
theorem negative_masks_iff (s : Fin k → Fin 7 → Bool) :
    (∃ x ∈ L.shortestLifts w, H.Signs x s) ↔ ∀ i, Hamming (s i) := by
  constructor
  · rintro ⟨x, hx, h⟩
    obtain ⟨t, ht, hm⟩ := H.negative_masks hx
    have he : s = t := by
      funext i g
      have hh := (h i g).symm.trans (ht i g)
      cases hs : s i g <;> cases ht' : t i g <;> simp [hs, ht'] at hh ⊢ <;> grind
    exact he.symm ▸ hm
  · intro hs
    obtain ⟨P, hP⟩ := Classical.axiomOfChoice fun i => H.integral i _ (hs i)
    have hp : ofInt (totalI P) = total fun i => mask (H.v i) (s i) := by
      rw [ofInt_totalI]
      exact congrArg total (funext hP)
    exact ⟨_, L.mem_shortestLifts.mpr
      ⟨⟨totalI P, rfl⟩, L.part_to_lift_iff.mp (H.masks_part hp)⟩, H.signs_of_bits hp⟩

end FJ.Lattices.LongShadows.IntLattice.HammingFrame
