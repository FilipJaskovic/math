import FJ.Combinatorics.PartialHadamards.OuterCount
import FJ.Combinatorics.PartialHadamards.OuterIndex
import FJ.Combinatorics.PartialHadamards.PathsMoves

/-!
# Lifting a local move

Keeping the column signs fixed, a single local move gives the same
intersection index and the same gain in the number of counted lines.
-/
namespace FJ.Combinatorics.PartialHadamards.OuterDesign.Valid

open FJ.Lattices.LongShadows

variable {p q u N : Nat} {D : OuterDesign q u N} {δ : IntVec (N*q)}
variable {B C : Fin N → ModCode p (q+1)} (hB : D.Valid δ B)
variable (i : Fin N) {F : ModCode p (q+1)}

private theorem retains_at (hm : ModCode.Move (B i) F) (j : Fin N) :
    rows (B j) ⊆ rows (if j = i then F else B j) := by
  by_cases he : j = i
  · subst j
    rw [if_pos rfl]
    exact hm.retains
  · rw [if_neg he]
    exact List.Subset.refl _

include hB

theorem retains (hC : D.Valid δ C) (hr : ∀ j, rows (B j) ⊆ rows (C j)) :
    rows (D.code δ B) ⊆ rows (D.code δ C) := by
  intro x hx
  obtain ⟨hrx, hn⟩ := mem_rows.mp hx
  obtain ⟨j, f, hf, hs, rfl⟩ := hB.row_iff.mp hrx
  exact mem_rows.mpr ⟨hC.row_embed j (K_of_retains (hr j) hf hs) hs, hn⟩

theorem replace (hm : ModCode.Move (B i) F) :
    D.Valid δ (fun j => if j = i then F else B j) := by
  apply hB.of_retains _ (retains_at i hm)
  intro j
  split
  · exact hm.target
  · exact hB.localCode j

theorem gain (hm : ModCode.Move (B i) F) :
    (D.code δ (fun j => if j = i then F else B j)).t + (B i).t =
    (D.code δ B).t + F.t := by
  let C := fun j => if j = i then F else B j
  have hp := List.perm_cons_erase (List.mem_finRange i)
  have he : (((List.finRange N).erase i).map fun j => (C j).t - 1) =
      (((List.finRange N).erase i).map fun j => (B j).t - 1) := by
    apply List.map_congr_left
    intro j hj
    simp only [C, if_neg (((List.nodup_finRange N).mem_erase_iff.mp hj).1)]
  have hs : 0 < (B i).t := List.length_pos_of_mem (hB.localCode i).ones_mem_rows
  have ht : 0 < F.t := List.length_pos_of_mem hm.target.ones_mem_rows
  rw [(hB.replace i hm).t_eq, hB.t_eq,
    (hp.map (fun j => (C j).t - 1)).sum_nat,
    (hp.map (fun j => (B j).t - 1)).sum_nat, List.map_cons, List.map_cons, he,
    List.sum_cons, List.sum_cons, show C i = F from if_pos rfl]
  omega

theorem index_replace (hm : ModCode.Move (B i) F) :
    (D.code δ B).index (D.code δ (fun j => if j = i then F else B j)) = (B i).index F := by
  let C := fun j => if j = i then F else B j
  let k := fun j => (B j).index (C j)
  have hp := List.perm_cons_erase (List.mem_finRange i)
  have he : ((List.finRange N).erase i).map k =
      List.replicate ((List.finRange N).erase i).length 1 := by
    apply List.map_eq_replicate_iff.mpr
    intro j hj
    simp only [k, C, if_neg (((List.nodup_finRange N).mem_erase_iff.mp hj).1)]
    exact (B j).index_self (by have := hB.sizes.p_ge; omega)
  rw [hB.index_eq (hB.replace i hm), (hp.map k).prod_nat,
    List.map_cons, he, List.prod_cons, List.prod_replicate_nat, Nat.one_pow, Nat.mul_one]
  simp [k, C]

theorem move (hm : ModCode.Move (B i) F) :
    ModCode.Move (D.code δ B) (D.code δ (fun j => if j = i then F else B j)) := by
  have hC := hB.replace i hm
  refine ⟨⟨hB.isCode, hC.isCode, ?_⟩, hB.retains hC (retains_at i hm)⟩
  rw [hB.index_replace i hm]
  exact hm.prime

theorem positiveMove (hm : ModCode.PositiveMove (B i) F) :
    ModCode.PositiveMove (D.code δ B) (D.code δ (fun j => if j = i then F else B j)) := by
  refine ⟨hB.move i hm.toMove, ?_⟩
  have := hB.gain i hm.toMove
  have := hm.gain
  omega

end FJ.Combinatorics.PartialHadamards.OuterDesign.Valid
