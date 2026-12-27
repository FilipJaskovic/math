import FJ.Combinatorics.PartialHadamards.PaleyIndex
import FJ.Combinatorics.PartialHadamards.LocalBasic
import FJ.Combinatorics.PartialHadamards.RecoveryProfile
import FJ.Combinatorics.PartialHadamards.AffineSums
import FJ.Combinatorics.PartialHadamards.ProductProjection

/-!
# Scalar tests on a quotient of order 49

A nontrivial pairing with a vector of the original code takes every
residue exactly seven times on a transversal. This one-dimensional
test suffices both for the loss estimate and the final obstruction.
-/

namespace FJ.Combinatorics.PartialHadamards.Paley

open FJ.Lattices.LongShadows RowClasses

variable {D : ModCode 7 28} {f x : IntVec 28} {l : List (IntVec 28)}

private theorem fiber_bound (hD : D.IsCode) (hi : D.index C = 49) (hf : f ∈ C)
    (hne : f ∉ D) (hl : ∀ x ∈ l, x ∈ D)
    (hp : l.Pairwise (fun x y => subInt x y ∉ C))
    (r : Fin 7) (he : ∀ x ∈ l, mod7 (dotI x f) = r) : l.length ≤ 7 := by
  let N := (ModCode.line 7 f).perp
  let K := D.inter N
  have hc : D.inter C ≤ K := fun hx =>
    ⟨hx.1, ModCode.mem_perp_line.mpr (code_C.orth hx.2 hf)⟩
  have hdk : D.index K = 7 ^ FJ.Lattices.LongShadows.Ω (D.index K) := ModCode.index_prime_pow D K Local.prime
  have hd : 1 < D.index K := by
    apply (D.index_gt_one_iff _ (by decide)).mpr
    intro h
    apply hne
    apply hD.mem_iff.mpr
    intro y hy
    rw [dotI_comm]
    exact ModCode.mem_perp_line.mp (h hy).2
  have hlow : 7 ≤ D.index K := by
    rw [hdk] at hd ⊢
    exact Nat.le_self_pow (by intro h; rw [h] at hd; contradiction) _
  have fact := ModCode.index_split (by decide : 0 < 7) hc (D.inter_le_left N)
  have hk : K.index C ≤ 7 := by
    have := Nat.mul_le_mul_right (K.index C) hlow
    rw [Nat.mul_comm (D.index K), ← fact, hi] at this
    omega
  cases l with
  | nil => decide
  | cons a l =>
    let g := fun x => subInt x a
    have hg : ∀ x ∈ (a :: l).map g, x ∈ K := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      refine ⟨D.sub_mem (hl x hx) (hl a List.mem_cons_self), ModCode.mem_perp_line.mpr ?_⟩
      unfold g
      rw [dotI_sub_left, Int.dvd_iff_emod_eq_zero]
      exact mod7_eq.mp ((he _ hx).trans (he a List.mem_cons_self).symm)
    have hpg : ((a :: l).map g).Pairwise (fun x y => subInt x y ∉ C) := by
      apply List.pairwise_map.mpr
      apply hp.imp
      intro x y h hh
      have eq : subInt (g x) (g y) = subInt x y := by funext j; simp only [g, subInt]; omega
      exact h (eq ▸ hh)
    have hb := ModCode.length_le_index (by decide) _ hg hpg
    rw [List.length_map] at hb
    exact Nat.le_trans hb hk

private def count (l : List (IntVec 28)) (f : IntVec 28) (r : Fin 7) : Int :=
  ((l.filter fun x => decide (mod7 (dotI x f) = r)).length : Int)

private theorem sum_count (l : List (IntVec 28)) (f : IntVec 28) (g : Fin 7 → Int) :
    sumListInt (l.map fun x => g (mod7 (dotI x f))) =
      sumFinInt fun r => count l f r * g r := by
  unfold sumFinInt
  rw [sumListInt_map_congr (List.finRange 7)
    (f := fun r => count l f r * g r)
    (g := fun r => sumListInt (l.map fun x => if r = mod7 (dotI x f) then g r else 0))
    (fun r _ => by
      unfold count
      rw [← Affine.sum_const, Affine.sum_filter]
      apply sumListInt_map_congr
      intro x _; simp [eq_comm])]
  rw [sumListInt_map_swap]
  apply sumListInt_map_congr
  intro x _
  rw [sumListInt_map_single _ (List.nodup_finRange _) _ g, if_pos (List.mem_finRange _)]

theorem uniform (hD : D.IsCode) (hi : D.index C = 49) (hf : f ∈ C)
    (hne : f ∉ D) (hl : ∀ x ∈ l, x ∈ D)
    (hp : l.Pairwise (fun x y => subInt x y ∉ C)) (hlen : l.length = 49) (g : Fin 7 → Int) :
    sumListInt (l.map fun x => g (mod7 (dotI x f))) = 7 * sumFinInt g := by
  have hle : ∀ r ∈ List.finRange 7, count l f r ≤ 7 := by
    intro r _
    apply Int.ofNat_le.mpr
    exact fiber_bound hD hi hf hne (fun x hx => hl x (List.mem_filter.mp hx).1)
      (hp.sublist List.filter_sublist) r (fun _ hx => of_decide_eq_true (List.mem_filter.mp hx).2)
  have hs : sumListInt ((List.finRange 7).map (count l f)) =
      sumListInt ((List.finRange 7).map fun _ => 7) := by
    have ht := sum_count l f (fun _ => 1)
    simp only [Int.mul_one, sumFinInt, Affine.sum_const, hlen] at ht
    rw [← ht, Affine.sum_const, List.length_finRange]; rfl
  have he := Affine.sum_equal_forces hle hs
  rw [sum_count, ← sumFinInt_mul_left]
  exact sumFinInt_congr fun r => by rw [he r (List.mem_finRange _)]

end FJ.Combinatorics.PartialHadamards.Paley
