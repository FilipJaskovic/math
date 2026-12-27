import FJ.Combinatorics.MaximalDeterminants.OpBlocks

/-! A square sign matrix and a restriction obtained by removing rows and columns. -/

namespace FJ.MaxDet.Recovery

variable {α β : Type} {I R E : List α} {J C L : List β} {S : Matrix α β}
  {n b : Rat} [DecidableEq α]

structure Ambient (I : List α) (J : List β) (S : Matrix α β) (n b : Rat) : Prop where
  rows : I.Nodup
  cols : J.Nodup
  row_size : (I.length : Rat) = n
  col_size : (J.length : Rat) = n
  signs : Signs S I J
  pos : 0 < n
  nn : 0 ≤ b
  small : b ≤ n
  error : gramError I J S (fun _ => n) ≤ b*b

structure Crop (I : List α) (J : List β) (S : Matrix α β) (n b : Rat)
    (R E : List α) (C L : List β) : Prop extends Ambient I J S n b where
  rowSplit : (R++E).Perm I
  colSplit : (C++L).Perm J

theorem error_expanded (d : I.Nodup) (s : Signs S I J) (i : (I.length : Rat) = n)
    (j : (J.length : Rat) = n) :
    gramError I J S (fun _ => n) = energy I I (gram J S)-n*n*n := by
  have f : innerM I I (gram J S) (diag fun _ => n) = n*n*n := by
    rw [inner_sum,total_congr (g := fun _ => n*n) (by
      intro k hk
      rw [dot_comm,dot]; unfold diag
      simp only [Rat.mul_assoc,mul_total,total_δ d hk,s.diag hk,j]),total_const,i]
    grind
  rw [gramError,energy_sub,f,energy_diag d,i]; grind

theorem Ambient.transposed [DecidableEq β] (h : Ambient I J S n b) :
    Ambient J I (transpose S) n b := by
  refine ⟨h.cols,h.rows,h.col_size,h.row_size,h.signs.transposed,h.pos,h.nn,h.small,?_⟩
  rw [error_expanded h.cols h.signs.transposed h.col_size h.row_size,← energy_gram,
    ← error_expanded h.rows h.signs h.row_size h.col_size]
  exact h.error

theorem Ambient.op (h : Ambient I J S n b) : OpBound I J S (2*n) := by
  intro x
  exact Rat.le_trans (scaled_op h.rows h.nn h.error x)
    (Rat.mul_le_mul_of_nonneg_right (by have := h.small; grind) (dot_nonneg _ _))

namespace Crop

variable (g : Crop I J S n b R E C L)
include g

theorem transposed [DecidableEq β] : Crop J I (transpose S) n b C L R E :=
  ⟨g.toAmbient.transposed,g.colSplit,g.rowSplit⟩

theorem rsub : R ⊆ I := fun _ h => g.rowSplit.subset (List.mem_append_left _ h)
theorem csub : C ⊆ J := fun _ h => g.colSplit.subset (List.mem_append_left _ h)
theorem esub : E ⊆ I := fun _ h => g.rowSplit.subset (List.mem_append_right _ h)
theorem lsub : L ⊆ J := fun _ h => g.colSplit.subset (List.mem_append_right _ h)

theorem dr : R.Nodup := (List.nodup_append.mp (g.rowSplit.symm.nodup g.rows)).1
theorem dc : C.Nodup := (List.nodup_append.mp (g.colSplit.symm.nodup g.cols)).1
theorem de : E.Nodup := (List.nodup_append.mp (g.rowSplit.symm.nodup g.rows)).2.1
theorem dl : L.Nodup := (List.nodup_append.mp (g.colSplit.symm.nodup g.cols)).2.1

theorem disjoint {j l : β} (hj : j ∈ C) (hl : l ∈ L) : j ≠ l :=
  fun e => (List.nodup_append.mp (g.colSplit.symm.nodup g.cols)).2.2 _ hj _ hl e

theorem rsize : (R.length : Rat) + E.length = n := by
  rw [← Rat.natCast_add,← List.length_append,g.rowSplit.length_eq,g.row_size]

theorem csize : (C.length : Rat) + L.length = n := by
  rw [← Rat.natCast_add,← List.length_append,g.colSplit.length_eq,g.col_size]

theorem bound : 0 ≤ 2*n := by have := g.pos; grind
theorem kept : Signs S R C := g.signs.restrict g.rsub g.csub
theorem removed : Signs S R L := g.signs.restrict g.rsub g.lsub

theorem main_op : OpBound R C S (2*n) :=
  g.toAmbient.op.block g.bound g.dr g.dc g.rsub g.csub

theorem side_op : OpBound R L S (2*n) :=
  g.toAmbient.op.block g.bound g.dr g.dl g.rsub g.lsub

theorem below_op : OpBound E C S (2*n) :=
  g.toAmbient.op.block g.bound g.de g.dc g.esub g.csub

theorem principal : energy R R (Band.dev J S n) ≤ b*b :=
  Rat.le_trans (energy_subset _ g.dr g.dr g.rsub g.rsub) g.error

end Crop
end FJ.MaxDet.Recovery
