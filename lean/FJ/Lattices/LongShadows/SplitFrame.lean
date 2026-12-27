import FJ.Lattices.LongShadows.SplitEmbedding
import FJ.Lattices.LongShadows.ModelEmbedding

/-!
# Orthogonal families of model frames

In the coordinates supplied by a frame, pairing the ambient lift
with the image of the model vector gives exactly fifteen. Hence this
image is an orthogonal part. With `k` disjoint frames these parts
exhaust the prescribed norm `15k`.
-/

namespace FJ.Lattices.LongShadows.IntLattice

open Model

variable {n k : Nat} {L : IntLattice n} {w : IntVec n}

/-- Equality of classes after splitting off k shorter Leech lattices. -/
def HasO23Class (L : IntLattice n) (w : IntVec n) (k : Nat) : Prop :=
  ∃ (m : Nat) (M : IntLattice m) (z : IntVec (23 * k + m)), 23 * k + m = n ∧
    LatticeEquivAt L w (orthSum (orthPow O23 k) M) z ∧
    SameMod2 z (joinVec (powVec O23_W k) (zeroInt m))

theorem O23_W_normNat : O23.normNat O23_W = 15 := by
  unfold normNat; rw [O23_W_norm]; rfl

theorem O23_pow_char (k : Nat) :
    (O23.orthPow k).IsCharCovector (ofInt (powVec O23_W k)) :=
  O23_W_char.powVec k

theorem O23_pow_norm (k : Nat) :
    (O23.orthPow k).normNat (powVec O23_W k) = 15 * k := by
  rw [normNat_powVec, O23_W_normNat]

theorem O23_pow_charMin (k : Nat) : (O23.orthPow k).charMin = 15 * (k : Rat) := by
  rw [charMin_orthPow, O23_charMin]

private theorem span_orth {a b : Fin 23 → RatVec n}
    (ho : ∀ i j, L.dotQ (a i) (b j) = 0)
    {x y : IntVec n} (hx : InSpan a (ofInt x)) (hy : InSpan b (ofInt y)) :
    L.dotI x y = 0 := by
  obtain ⟨c, hc⟩ := hx
  obtain ⟨d, hd⟩ := hy
  apply Rat.intCast_inj.mp
  rw [← L.dotQ_ofInt, hc, hd, axes_pairing]
  apply sumFinRat_zero
  intro i
  have he : L.dotQ (a i) (linCombRat d b) = L.dotQ (linCombRat d b) (a i) :=
    L.bilin.dot_comm _ _
  rw [he, axes_pairing]
  apply Rat.mul_eq_zero.mpr
  right
  apply sumFinRat_zero
  intro j
  rw [(show L.dotQ (b j) (a i) = 0 from (L.bilin.dot_comm _ _).trans (ho i j)),
    Rat.mul_zero]

private theorem frame_part {a : Fin 23 → RatVec n}
    (ha : Frame L w a) {f : IntVec 23 → IntVec n} (hf : PreservesDot O23 L f)
    (he : ofInt (f O23_W) = linCombRat (ofInt W) a) : L.IsPart w (f O23_W) := by
  have h := ((realizes_double _ _ _).mpr he).w_pair ha.coord
  rw [ip_smul, W_norm] at h
  rw [IsPart, hf.norm, O23_W_norm]
  omega

theorem split_embedded_frames (hw : L.normNat w = 15 * k)
    (a : Fin k → Fin 23 → RatVec n) (ha : ∀ i, Frame L w (a i))
    (hp : ∀ i j, i ≠ j → ∀ u v, L.dotQ (a i u) (a j v) = 0)
    (f : Fin k → IntVec 23 → IntVec n)
    (hf : ∀ i, PreservesDot O23 L (f i))
    (hs : ∀ i x, InSpan (a i) (ofInt (f i x)))
    (he : ∀ i, ofInt (f i O23_W) = linCombRat (ofInt W) (a i)) :
    ∃ (m : Nat) (M : IntLattice m), 23 * k + m = n ∧
      LatticeEquivAt L w (orthSum (orthPow O23 k) M) (joinVec (powVec O23_W k) (zeroInt m)) :=
  split_power O23_unimodular hf
    (fun i j hij x y => span_orth (hp i j hij) (hs i x) (hs j y))
    (fun i => frame_part (ha i) (hf i) (he i))
    (by rw [O23_W_normNat, hw])

/-- Split the model lattices recovered by the frames of §11. -/
theorem split_of_frames (hw : L.normNat w = 15 * k)
    (a : Fin k → Fin 23 → RatVec n) (ha : ∀ i, Frame L w (a i))
    (hp : ∀ i j, i ≠ j → ∀ u v, L.dotQ (a i u) (a j v) = 0) :
    ∃ (m : Nat) (M : IntLattice m), 23 * k + m = n ∧
      LatticeEquivAt L w (orthSum (orthPow O23 k) M) (joinVec (powVec O23_W k) (zeroInt m)) :=
  split_embedded_frames hw a ha hp (fun i => Classical.choose (ha i).embed)
    (fun i => (Classical.choose_spec (ha i).embed).2.1)
    (fun i => (Classical.choose_spec (ha i).embed).2.2.1)
    (fun i => (Classical.choose_spec (ha i).embed).2.2.2)

theorem hasO23Class_of_frames (hw : L.normNat w = 15 * k)
    (a : Fin k → Fin 23 → RatVec n) (ha : ∀ i, Frame L w (a i))
    (hp : ∀ i j, i ≠ j → ∀ u v, L.dotQ (a i u) (a j v) = 0) :
    L.HasO23Class w k := by
  obtain ⟨m, M, hr, he⟩ := split_of_frames hw a ha hp
  exact ⟨m, M, _, hr, he, SameMod2.refl _⟩

theorem HasO23Class.equiv (h : L.HasO23Class w k) :
    ∃ (m : Nat) (M : IntLattice m), 23 * k + m = n ∧
      LatticeEquiv L (orthSum (orthPow O23 k) M) := by
  obtain ⟨m, M, _, hr, he, _⟩ := h
  exact ⟨m, M, hr, he.equiv⟩

theorem HasO23Class.equiv_of_rank (h : L.HasO23Class w k) (hn : n = 23 * k) :
    LatticeEquiv L (orthPow O23 k) := by
  obtain ⟨m, M, hr, he⟩ := h.equiv
  have hm : m = 0 := by omega
  subst m
  exact he.trans (LatticeEquiv.orthSum_zero _ _)

end FJ.Lattices.LongShadows.IntLattice
