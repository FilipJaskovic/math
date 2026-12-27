import FJ.Combinatorics.PartialHadamards.OuterDual

/-!
# Additivity of the deficit

A characteristic vector in the global lattice is a tuple of local
characteristic vectors. Thus its minimum norm comes from independently
minimizing each component.
-/
namespace FJ.Combinatorics.PartialHadamards.OuterDesign.Valid

open FJ.Lattices.LongShadows

variable {p q u N : Nat} {D : OuterDesign q u N} {δ : IntVec (N*q)}
variable {B : Fin N → ModCode p (q+1)} (hB : D.Valid δ B)

private theorem summed_bound (k : Fin N → Nat) (I : List (Fin N)) (q : Nat) :
    sumListInt (I.map fun i => ((q+1 : Nat) : Int) - 1 - 8 * (k i : Int)) =
      ((I.length * q : Nat) : Int) - 8 * ((I.map k).sum : Int) := by
  induction I with
  | nil => simp
  | cons i I ih =>
    rw [List.map_cons, sumListInt_cons, ih, List.length_cons, Nat.succ_mul,
      List.map_cons, List.sum_cons]
    omega

private theorem sum_mono {f g : Fin N → Int} (h : ∀ i, f i ≤ g i) :
    sumFinInt f ≤ sumFinInt g := by
  unfold sumFinInt
  induction List.finRange N with
  | nil => exact Int.le_refl _
  | cons i I ih =>
    rw [List.map_cons, List.map_cons, sumListInt_cons, sumListInt_cons]
    exact Int.add_le_add (h i) ih

include hB

private theorem char_scale (x : Int) :
    (2 * ((N*q : Nat) : Int) ∣ ((q*u : Nat) : Int) * x) ↔
      (2 * ((q+1 : Nat) : Int) ∣ x) := by
  rw [hB.sizes.size_int, ← Int.mul_assoc, Int.mul_comm (2 * _),
    Int.mul_dvd_mul_iff_left (by have := hB.sizes.b_pos; omega)]

theorem char_iff {f : Fin N → IntVec (q+1)} (hf : ∀ i, (B i).K (f i)) :
    ScaledChar (D.code δ B).L (D.combine δ f) ↔ ∀ i, ScaledChar (B i).K (f i) := by
  have hs : ∀ i, sumFinInt (f i) = 0 := fun i => (hf i).2.1
  rw [hB.L_eq]
  constructor
  · intro hc i
    refine ⟨hf i, fun y hy => ?_⟩
    have hd := hc.2 _ (D.embed_mem δ hy)
    rw [D.dot_combine_embed hB.sign i hs hy.2.1,
      D.dot_embed_self hB.sign i hy.2.1 hy.2.1, ← Int.mul_sub, hB.char_scale] at hd
    exact hd
  · intro hc
    refine ⟨⟨f, hf, rfl⟩, ?_⟩
    rintro _ ⟨g, hg, rfl⟩
    have ht : ∀ i, sumFinInt (g i) = 0 := fun i => (hg i).2.1
    rw [D.dot_combine hB.sign hs ht, D.dot_combine hB.sign ht ht, ← Int.mul_sub,
      hB.char_scale, ← sumFinInt_sub]
    exact sum_divisible fun i => (hc i).2 _ (hg i)

private theorem total_min :
    ((q*u : Nat) : Int) * (sumFinInt fun i =>
      ((q+1 : Nat) : Int) * (((q+1 : Nat) : Int) - 1 - 8 * ((B i).d : Int))) =
    ((N*q : Nat) : Int) *
      (((N*q : Nat) : Int) - 8 * (((List.finRange N).map fun i => (B i).d).sum : Int)) := by
  have he := summed_bound (fun i => (B i).d) (List.finRange N) q
  rw [List.length_finRange] at he
  rw [sumFinInt_mul_left, ← Int.mul_assoc, Int.mul_comm ((q*u : Nat) : Int),
    ← hB.sizes.size_int, sumFinInt, he]

theorem d_eq : (D.code δ B).d = ((List.finRange N).map fun i => (B i).d).sum := by
  have h := hB.sizes
  have hL := hB.isCode.L_min h.global_width h.m_ge h.m_odd
  have hK := fun i => (hB.localCode i).K_min h.width h.p_ge h.p_odd
  suffices he : ((N*q : Nat) : Int) * (((N*q : Nat) : Int) - 8 * ((D.code δ B).d : Int)) =
      ((N*q : Nat) : Int) *
        (((N*q : Nat) : Int) - 8 * (((List.finRange N).map fun i => (B i).d).sum : Int)) by
    have := Int.eq_of_mul_eq_mul_left (by have := h.n_pos; omega) he
    omega
  rw [← hB.total_min]
  apply Int.le_antisymm
  · obtain ⟨f, hf⟩ := Classical.axiomOfChoice fun i => (hK i).1
    have hk := fun i => (hf i).1.1
    have hs := fun i => (hk i).2.1
    have hl := hL.2 _ ((hB.char_iff hk).mpr fun i => (hf i).1)
    rw [D.dot_combine hB.sign hs hs, sumFinInt_congr (fun i => (hf i).2)] at hl
    exact hl
  · obtain ⟨x, hx, he⟩ := hL.1
    have hm := hx.1
    rw [hB.L_eq] at hm
    obtain ⟨g, hg, rfl⟩ := hm
    have hs := fun i => (hg i).2.1
    have hc := (hB.char_iff hg).mp hx
    rw [← he, D.dot_combine hB.sign hs hs]
    exact Int.mul_le_mul_of_nonneg_left (sum_mono fun i => (hK i).2 _ (hc i)) (by omega)

end FJ.Combinatorics.PartialHadamards.OuterDesign.Valid
