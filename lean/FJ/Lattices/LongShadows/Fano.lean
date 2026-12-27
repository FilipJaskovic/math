import FJ.Lattices.LongShadows.FanoRelations
import FJ.Lattices.LongShadows.FramesBasic

/-!
# Independence and the Hamming equations

Reduce any relation to a subset of the three basis positions a,c,s in
each seven. The two four-position differences force a and c to be
absent. The remaining positions s belong to distinct triangles of the
disjoint leading list, so none can occur. This proves independence of
the binary three-spaces for arbitrary numbers of blocks.
-/

namespace FJ.Lattices.LongShadows.IntLattice.Fano.System

variable {α : Type} [DecidableEq α] {k : Nat}
variable {S : System α k} {T U : List α}

private theorem basisMask_true {x : IntVec 3} {g : Fin 7} :
    basisMask x g = true ↔
      (g = 0 ∧ x 0 % 2 ≠ 0) ∨ (g = 1 ∧ x 1 % 2 ≠ 0) ∨ (g = 3 ∧ x 2 % 2 ≠ 0) := by
  have h : g ∈ ([0,1,2,3,4,5,6] : List (Fin 7)) := List.mem_finRange g
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [basisMask]
  change (!decide (x 2 % 2 = 0)) = true ↔ ¬x 2 % 2 = 0
  simp

namespace Blocks

variable (A : S.Blocks T U)

theorem mem_mask {w : Fin k → Fin 7 → Bool} {v : α} :
    v ∈ mask A.f w ↔ ∃ i j, w i j = true ∧ A.f i j = v := by
  simp [mask]

theorem selected (w : Fin k → Fin 7 → Bool) (i : Fin k) (j : Fin 7) :
    A.f i j ∈ mask A.f w ↔ w i j = true := by
  constructor
  · intro hm
    obtain ⟨i', j', h, he⟩ := A.mem_mask.mp hm
    obtain ⟨rfl, rfl⟩ := A.inj i' j' i j he
    exact h
  · exact fun h => A.mem_mask.mpr ⟨i, j, h, rfl⟩

theorem mask_nodup (w : Fin k → Fin 7 → Bool) : (mask A.f w).Nodup := by
  apply List.Nodup.sublist _ A.nodup
  unfold mask all
  generalize List.finRange k = l
  induction l with
  | nil => exact .slnil
  | cons i l ih => exact (List.filter_sublist.map (A.f i)).append ih

theorem mask_active (w : Fin k → Fin 7 → Bool) : ∀ v ∈ mask A.f w, S.active v := by
  intro v hv
  obtain ⟨i,j,_,rfl⟩ := A.mem_mask.mp hv
  exact A.active i j

/-- The basis positions corresponding to a list of three-bit syndromes. -/
def normal (x : Fin k → IntVec 3) : List α := mask A.f fun i => basisMask (x i)

theorem normalize (w : Fin k → Fin 7 → Bool) :
    S.SumEq (mask A.f w) (A.normal fun i => checks (w i)) :=
  SumEq.flatMap _ fun i => (A.B i).normalize (w i)

private theorem tests {x : Fin k → IntVec 3} (hr : S.rel (A.normal x)) (i : Fin k) :
    x i 0 % 2 = 0 ∧ x i 1 % 2 = 0 := by
  have hn : (A.normal x).Nodup := A.mask_nodup _
  have ha : ∀ v ∈ A.normal x, S.active v := A.mask_active _
  have h₁ := (A.B i).first.even hn ha hr
  have h₂ := (A.B i).second.even hn ha hr
  rw [hits_comm hn (A.B i).first.nodup] at h₁
  rw [hits_comm hn (A.B i).second.nodup] at h₂
  change hits [A.f i 0, A.f i 2, A.f i 6, A.f i 4] (A.normal x) % 2 = 0 at h₁
  change hits [A.f i 2, A.f i 1, A.f i 6, A.f i 5] (A.normal x) % 2 = 0 at h₂
  have hz : hits [] (A.normal x) = 0 := rfl
  simp only [hits_cons, hz] at h₁ h₂
  simp [normal, A.selected, basisMask_true] at h₁ h₂
  grind

/-- The only possible residual position in each block is s. The triangle
through it in U would force c to be present as well. -/
theorem independent {x : Fin k → IntVec 3} (hr : S.rel (A.normal x)) :
    ∀ i j, x i j % 2 = 0 := by
  have ht := A.tests hr
  have hs : ∀ v ∈ A.normal x, ∃ i, (A.B i).s = v := by
    intro v hv
    obtain ⟨i, g, hg, rfl⟩ := A.mem_mask.mp hv
    rcases basisMask_true.mp hg with ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, _⟩
    · exact False.elim (h (ht i).1)
    · exact False.elim (h (ht i).2)
    · exact ⟨i, rfl⟩
  have hu : A.normal x ⊆ U := by
    intro v hv
    obtain ⟨i,rfl⟩ := hs v hv
    exact (A.B i).line.third
  intro i j
  have hz : x i 2 % 2 = 0 := by
    apply Classical.byContradiction
    intro he
    have hm : A.f i 3 ∈ A.normal x :=
      (A.selected _ i 3).mpr (basisMask_true.mpr (.inr (.inr ⟨rfl, he⟩)))
    have hh := (A.B i).line.closure hu (A.mask_nodup _) hr (x := (A.B i).s) (by simp) hm
    obtain ⟨j', he'⟩ := hs (A.B i).c (hh (by simp))
    exact (A.B j').s_out (he'.symm ▸ (A.B i).first.old.third)
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hj with rfl | rfl | rfl
  · exact (ht i).1
  · exact (ht i).2
  · exact hz

theorem normal_iff (x : Fin k → IntVec 3) :
    S.rel (A.normal x) ↔ ∀ i j, x i j % 2 = 0 := by
  refine ⟨A.independent, fun h => ?_⟩
  have he : A.normal x = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro v hv
    obtain ⟨i, g, hg, _⟩ := A.mem_mask.mp hv
    simp [basisMask_true, h] at hg
  rw [he]
  exact S.rel_nil

theorem hamming (w : Fin k → Fin 7 → Bool) :
    S.rel (mask A.f w) ↔ ∀ i, Frames.Hamming (w i) :=
  (A.normalize w).rel_iff.trans (A.normal_iff _)

end Blocks

/-- Recover k independent binary three-spaces. Their seven nonzero
columns label all active positions, with exactly the Hamming relations. -/
theorem classify (S : System α k) :
    ∃ f : Fin k → Fin 7 → α, (∀ v, S.active v ↔ ∃ i j, f i j = v) ∧
      (∀ i j i' j', f i j = f i' j' → i = i' ∧ j = j') ∧
      (∀ s, S.rel (mask f s) ↔ ∀ i, Frames.Hamming (s i)) := by
  obtain ⟨T, ht⟩ := S.exists_lead
  obtain ⟨_, ⟨A⟩⟩ := blocks_of_lead ht
  exact ⟨A.f, A.cover, A.inj, A.hamming⟩

end FJ.Lattices.LongShadows.IntLattice.Fano.System
