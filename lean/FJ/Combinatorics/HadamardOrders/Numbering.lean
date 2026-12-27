import FJ.Combinatorics.HadamardOrders.BlockProduct
import FJ.Combinatorics.HadamardOrders.Paired

/-! Renumber the coordinates of a finite square matrix. -/
namespace Skew.Numbering
open Index Poly Band
set_option linter.unusedSectionVars false

variable {α β γ : Type} [Index α] [DecidableEq α] [Index β] [DecidableEq β]

def Unique (f : α → β) := ∀ y, ∃ x, ∀ t, f t = y ↔ t = x

theorem Unique.eq {f : α → β} (h : Unique f) (i j : α) : f i = f j ↔ i = j := by
  obtain ⟨x,g⟩ := h (f j)
  rw [g,← (g j).mp rfl]

theorem Unique.inv (f : α → β) (g : β → α) (a : ∀ i, g (f i) = i)
    (b : ∀ j, f (g j) = j) : Unique f := by
  intro j
  exact ⟨g j,fun i => ⟨fun e => by rw [← e,a],fun e => by rw [e,b]⟩⟩

theorem renumber (e : size β = size α) : ∃ f : β → α, Unique f := by
  let ord (x : β) : Fin (size β) := Classical.choose (List.get_of_mem (mem x))
  have o (x : β) : label (ord x) = x := Classical.choose_spec (List.get_of_mem (mem x))
  have l (i : Fin (size β)) : ord (label i) = i := (label_inj _ _).mp (o _)
  let f (x : β) : α := label (Fin.cast e (ord x))
  refine ⟨f,fun y => ?_⟩
  obtain ⟨i,rfl⟩ := (show ∃ i : Fin (size α), label i = y from List.get_of_mem (mem y))
  refine ⟨label (Fin.cast e.symm i),fun t => ?_⟩
  change label (Fin.cast e (ord t)) = label i ↔ _
  rw [label_inj]
  constructor
  · intro d
    have u : ord t = Fin.cast e.symm i := by
      exact congrArg (Fin.cast e.symm) d
    exact (o t).symm.trans (congrArg label u)
  · intro d; rw [d,l];rfl

theorem reindex {f : β → α} (e : Unique f) (g : α → Int) :
    sum elems (fun i => g (f i)) = sum elems g :=
  congrArg (fun M : Mat Bool => M false false)
    (total_reindex f e (fun t => ⟨fun _ _ => g t⟩))

theorem rows {f : β → α} {M : Mat α} {v : Int}
    (e : Unique f) (a : M * Mᵀ = v •ₘ 1) :
    change f M * (change f M)ᵀ = v •ₘ 1 := by
  ext i j
  have g := reindex e (fun k => M (f i) k * M (f j) k)
  change sum elems (fun t => M (f i) (f t) * M (f j) (f t)) = _
  rw [g]
  change (M * Mᵀ) (f i) (f j) = _
  rw [a]; simp only [scale_at,one_at,e.eq]

theorem norm {f : β → α} {M : Mat α} {v : Int}
    (e : Unique f) (a : Norm M v) : Norm (change f M) v :=
  ⟨rows e a.rows,rows (M:=Mᵀ) e a.cols⟩

end Skew.Numbering
