import FJ.Combinatorics.PartialHadamards.OuterRows

/-!
# Counting the rows of an outer product

Remove the all-ones line locally, embed, and normalize again. These
lists have no repeated lines, including across different summands.
-/
namespace FJ.Combinatorics.PartialHadamards.OuterDesign

open Classical FJ.Lattices.LongShadows

variable {p q u N : Nat} (D : OuterDesign q u N) (δ : IntVec (N*q))
variable (B : Fin N → ModCode p (q+1))

noncomputable def rowBlock (i : Fin N) : List (IntVec (N*q)) :=
  ((rows (B i)).erase (PartialHadamards.ones _)).map fun f => orient (D.embed δ i f)

namespace Valid

variable {D δ B} (hB : D.Valid δ B)
include hB

theorem mem_local_rows {i : Fin N} {f : IntVec (q+1)} :
    f ∈ (rows (B i)).erase (PartialHadamards.ones _) ↔ (B i).K f ∧ IsSign f ∧ Normalized f := by
  rw [(rows_nodup _).mem_erase_iff]
  constructor
  · rintro ⟨hne, hf⟩
    have h := hB.sizes
    have hx := (hB.localCode i).rows_orth h.width h.p_ge h.p_odd hf
      (hB.localCode i).ones_mem_rows hne
    rw [dotI_ones_right] at hx
    obtain ⟨hr, hn⟩ := mem_rows.mp hf
    exact ⟨ModCode.K_iff.mpr ⟨hr.mem_L, hx⟩, hr.2.1, hn⟩
  · rintro ⟨hf, hs, hn⟩
    refine ⟨?_, mem_rows.mpr ⟨⟨hf.1, hs, Or.inl hf.2.1⟩, hn⟩⟩
    intro he
    have := hf.2.1
    rw [he, sum_ones] at this
    omega

theorem mem_rowBlock {i : Fin N} {x : IntVec (N*q)} :
    x ∈ D.rowBlock δ B i ↔
      ∃ f, (B i).K f ∧ IsSign f ∧ orient (D.embed δ i f) = x := by
  rw [rowBlock, List.mem_map]
  constructor
  · rintro ⟨f, hf, he⟩
    obtain ⟨hk, hs, _⟩ := hB.mem_local_rows.mp hf
    exact ⟨f, hk, hs, he⟩
  · rintro ⟨f, hf, hs, rfl⟩
    rcases hs.normalized_or_neg with hn | hn
    · exact ⟨f, hB.mem_local_rows.mpr ⟨hf, hs, hn⟩, rfl⟩
    refine ⟨negInt f, hB.mem_local_rows.mpr
      ⟨(B i).K_subgroup.neg_mem hf, hs.neg, hn⟩, ?_⟩
    rw [D.embed_neg]
    rcases (D.embed_sign hB.sign i hs).normalized_or_neg with h | h
    · exact (h.orient_neg_eq hB.sizes.n_pos).trans h.orient_eq.symm
    · have he := h.orient_neg_eq hB.sizes.n_pos
      rw [show negInt (negInt (D.embed δ i f)) = D.embed δ i f by
        funext k; simp [negInt]] at he
      exact h.orient_eq.trans he.symm

private theorem line_ne {i j : Fin N} {f g : IntVec (q+1)}
    (hf : (B i).K f) (hs : IsSign f) (hg : (B j).K g)
    (horth : i = j → dotI f g = 0) :
    orient (D.embed δ i f) ≠ orient (D.embed δ j g) := by
  have he := D.dot_embed hB.sign i j hf.2.1 hg.2.1
  split at he <;> try rw [horth (by assumption), Int.mul_zero] at he
  all_goals
    intro h
    have hn := orient_orth he
    have hx := (mem_rows.mp (hB.row_embed i hf hs).orient_mem).1.2.1.dot_self
    rw [← h, hx] at hn
    have := hB.sizes.n_pos
    omega

theorem rowBlocks_nodup :
    ((List.finRange N).flatMap (D.rowBlock δ B)).Nodup := by
  refine List.pairwise_flatMap.mpr ⟨?_, ?_⟩
  · intro i _
    apply nodup_map_on ((rows_nodup (B i)).erase _)
    intro f hf g hg he
    apply Classical.byContradiction
    intro hne
    obtain ⟨hk, hs, _⟩ := hB.mem_local_rows.mp hf
    have h := hB.sizes
    have ho := (hB.localCode i).rows_orth h.width h.p_ge h.p_odd
      ((rows_nodup _).mem_erase_iff.mp hf).2 ((rows_nodup _).mem_erase_iff.mp hg).2 hne
    exact hB.line_ne hk hs (hB.mem_local_rows.mp hg).1 (fun _ => ho) he
  · apply (List.nodup_finRange N).imp
    intro i j hij x hx y hy
    obtain ⟨f, hf, hs, rfl⟩ := hB.mem_rowBlock.mp hx
    obtain ⟨g, hg, _, rfl⟩ := hB.mem_rowBlock.mp hy
    exact hB.line_ne hf hs hg (fun h => False.elim (hij h))

theorem rows_perm :
    (rows (D.code δ B)).Perm ((List.finRange N).flatMap (D.rowBlock δ B)) := by
  apply (List.perm_ext_iff_of_nodup (rows_nodup _) hB.rowBlocks_nodup).mpr
  intro x
  rw [List.mem_flatMap]
  constructor
  · intro hx
    obtain ⟨hr, hn⟩ := mem_rows.mp hx
    obtain ⟨i, f, hf, hs, rfl⟩ := hB.row_iff.mp hr
    exact ⟨i, List.mem_finRange i, hB.mem_rowBlock.mpr ⟨f, hf, hs, hn.orient_eq⟩⟩
  · rintro ⟨i, _, hx⟩
    obtain ⟨f, hf, hs, rfl⟩ := hB.mem_rowBlock.mp hx
    exact (hB.row_embed i hf hs).orient_mem

theorem t_eq : (D.code δ B).t = ((List.finRange N).map fun i => (B i).t - 1).sum := by
  unfold ModCode.t
  rw [hB.rows_perm.length_eq, List.length_flatMap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  rw [rowBlock, List.length_map, List.length_erase_of_mem (hB.localCode i).ones_mem_rows]

private theorem counts (I : List (Fin N)) :
    (I.map fun i => (B i).t - 1).sum + (I.map fun i => (B i).r).sum = I.length * q := by
  induction I with
  | nil => simp
  | cons i I ih =>
    have h := hB.sizes
    have := (hB.localCode i).t_add_r h.width h.p_ge h.p_odd
    have : 0 < (B i).t := List.length_pos_of_mem (hB.localCode i).ones_mem_rows
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

theorem r_eq : (D.code δ B).r = ((List.finRange N).map fun i => (B i).r).sum := by
  have h := hB.sizes
  have ht := hB.isCode.t_add_r h.global_width h.m_ge h.m_odd
  have hs := hB.counts (List.finRange N)
  rw [hB.t_eq] at ht
  rw [List.length_finRange] at hs
  omega

end Valid
end FJ.Combinatorics.PartialHadamards.OuterDesign
