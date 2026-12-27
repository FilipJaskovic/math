import FJ.Combinatorics.MaximalDeterminants.Hamming

/-! Signed row labels and their separation in a near-orthogonal matrix. -/

namespace FJ.MaxDet

variable {α β : Type} {I : List α} {J : List β} {H S : Matrix α β}
  {p q : α × Rat} {n b : Rat}

structure Relabel (I : List α) where
  label : α → α × Rat
  perm : (I.map (fun i => (label i).1)).Perm I
  sign : ∀ i ∈ I, Sign (label i).2

theorem Relabel.mem (u : Relabel I) {i : α} (hi : i ∈ I) : u.label i ∈ signed I :=
  mem_signed.mpr ⟨u.perm.subset (List.mem_map.mpr ⟨i,hi,rfl⟩),u.sign i hi⟩

def imageRows (H : Matrix α β) (v : Relabel J) (p : α × Rat) (j : β) :=
  srow H p (v.label j).1*(v.label j).2

def aligned (H : Matrix α β) (u : Relabel I) (v : Relabel J) : Matrix α β :=
  fun i => imageRows H v (u.label i)

theorem aligned_transpose (H : Matrix α β) (u : Relabel I) (v : Relabel J) :
    transpose (aligned H u v) = aligned (transpose H) v u := by
  funext i j; unfold transpose aligned imageRows srow; grind

theorem dist_imageRows (v : Relabel J) (H : Matrix α β) (p q : α × Rat) :
    dist J (imageRows H v p) (imageRows H v q) = dist J (srow H p) (srow H q) := by
  unfold dist
  rw [← total_perm v.perm (fun j => tick (srow H p j ≠ srow H q j)),total_map]
  apply total_congr
  intro j hj
  have t := v.sign j hj
  unfold imageRows
  congr 1; apply propext; unfold Sign at t; grind

theorem Recovery.Ambient.separated [DecidableEq α] (g : Recovery.Ambient I J H n b)
    (a : 3*b ≤ n) (i : p ∈ signed I) (j : q ∈ signed I) (d : p ≠ q) :
    n ≤ 3*dist J (srow H p) (srow H q) := by
  have h := dist_signed g.signs i j
  obtain ⟨ip,u⟩ := mem_signed.mp i
  obtain ⟨iq,v⟩ := mem_signed.mp j
  rw [g.col_size] at h
  by_cases e : p.1 = q.1
  · have ne : p.2 ≠ q.2 := fun c => d (Prod.ext e c)
    rw [e,g.signs.diag iq,g.col_size] at h
    have := g.pos; unfold Sign at *; grind
  let A := subM (gram J H) (diag fun _ => n)
  have f : gram I A p.1 p.1 ≤ b*b :=
    Rat.le_trans (term_le_total (f := fun i => gram I A i i)
      (fun _ _ => dot_nonneg _ _) ip) g.error
  have s := abs_square g.nn (Rat.le_trans (row_entry_le iq) f)
  have k : A p.1 q.1 = gram J H p.1 q.1 := by unfold A subM diag; rw [δ_zero e]; grind
  rw [k] at s
  have := ((u.mul v).absLe.mul s).2; grind

theorem Recovery.Ambient.separated_image [DecidableEq α] (g : Recovery.Ambient I J H n b)
    (a : 3*b ≤ n) (v : Relabel J) (i : p ∈ signed I) (j : q ∈ signed I) (d : p ≠ q) :
    J.length ≤ 3*dist J (imageRows H v p) (imageRows H v q) := by
  rw [g.col_size,dist_imageRows]; exact g.separated a i j d

end FJ.MaxDet
