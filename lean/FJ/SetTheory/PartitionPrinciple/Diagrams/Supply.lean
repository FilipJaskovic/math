import FJ.SetTheory.PartitionPrinciple.Diagrams.Alignments

/-!
Exact availability of copied labels. The high case uses only
the active root of the intersection, while the low case needs
the horizontal coordinate as well.
-/
namespace DiagramSupply
open LiftedProbe DiagramAlignments Data
open Order (trans)
open Cones

variable {H P : Type 1} [Horizontal H] [Data P H]

class Position (P : Type 1) (H : outParam (Type 1)) [Horizontal H] [Data P H]
    extends Cones P H where
  contained : ∀ {x y : P}, Fits x y → x ≤ x*y
  reflect : ∀ {x y z : P}, Fits x y → Fits x z → x*y ≤ x*z → y ≤ z

variable {α β M N k f w : P} {x : H} {U : P → Prop}

/-- The common copy is k = α E. The parameter M is one of the new
embeddings and 'base' identifies its copy of β with k. -/
structure Copy (α β M k : P) (U : P → Prop) : Prop where
  fits : Fits M β
  base : M*β = k
  contains : α ≤ k
  inside : ∀ {f}, U f → f ≤ M
  stop : ∀ {f j}, f ≤ α → ¬ U f → Join f M j → act j = act k

def HorizontalStop (α M k : P) (U : P → Prop) : Prop :=
  ∀ {f j}, f ≤ α → ¬ U f → Join f M j → hor j = hor k

variable [Position P H]

theorem parentAfter (c : Copy α β M k U) (p : hor k ≤ hor M * x) : hor β ≤ x := by
  rw [← c.base,horProduct c.fits] at p
  exact (Horizontal.prefLe _).mp p

theorem childAfter (c : Copy α β M k U) (a : Fits M w) (h : k ≤ M*w) : β ≤ w :=
  Position.reflect c.fits a (by rwa [c.base])

theorem distinctParents (c : Copy α β M k U) (out : ¬ hor β ≤ x)
    (h : Join (hor M) (hor N) (hor k)) : hor M*x ≠ hor N*x := by
  intro e
  have a : hor N ≤ hor M*x := by rw [e]; exact Horizontal.mulExt _ _
  exact out (parentAfter c (h.least (Horizontal.mulExt _ _) a))

theorem distinctChildren (c : Copy α β M k U) (out : ¬ β ≤ w) (a : Fits M w)
    (b : Fits N w) (h : Join M N k) : M*w ≠ N*w := by
  intro e
  have t : N ≤ M*w := by rw [e]; exact Position.contained b
  exact out (childAfter c a (h.least (Position.contained a) t))

theorem copiedParent (c : Copy α β M k U) (top : HorizontalStop α M k U)
    (out : ¬ hor β ≤ x) (fα : f ≤ α) :
    hor f ≤ hor M*x ↔ U f := by
  constructor
  · intro seen
    apply Classical.byContradiction
    intro miss
    have mk : M ≤ k := c.base ▸ Position.contained c.fits
    obtain ⟨j,h,t⟩ := intersection ⟨k,trans fα c.contains,mk⟩
    have le := t.least seen (Horizontal.mulExt _ _)
    rw [top fα miss h] at le
    exact out (parentAfter c le)
  · exact fun u => trans (horiz (c.inside u)) (Horizontal.mulExt _ _)

theorem copiedLowChild (c : Copy α β M k U) (top : HorizontalStop α M k U)
    (out : ¬ β ≤ w) (a : Fits M w) (fα : f ≤ α) :
    f ≤ M*w ↔ U f := by
  constructor
  · intro seen
    apply Classical.byContradiction
    intro miss
    have mk : M ≤ k := c.base ▸ Position.contained c.fits
    obtain ⟨j,h,_⟩ := intersection ⟨k,trans fα c.contains,mk⟩
    have jk := h.least (trans fα c.contains) mk
    have inside := h.least seen (Position.contained a)
    have kj := vertical jk Order.rfl (top fα miss h).symm (leOfEq (c.stop fα miss h).symm)
    exact out (childAfter c a (trans kj inside))
  · exact fun u => trans (c.inside u) (Position.contained a)

theorem copiedHighChild (c : Copy α β M k U)
    (out : ¬ act β ≤ act w) (a : Fits M w) (fα : f ≤ α) :
    f ≤ M*w ↔ U f := by
  constructor
  · intro seen
    apply Classical.byContradiction
    intro miss
    obtain ⟨j,h,_⟩ := intersection ⟨_,seen,Position.contained a⟩
    have le := active (h.least seen (Position.contained a))
    rw [c.stop fα miss h,← c.base,actProduct c.fits,actProduct a] at le
    exact out ((Horizontal.prefLe _).mp le)
  · exact fun u => trans (c.inside u) (Position.contained a)

end DiagramSupply

#print axioms DiagramSupply.distinctParents
#print axioms DiagramSupply.distinctChildren
#print axioms DiagramSupply.copiedParent
#print axioms DiagramSupply.copiedLowChild
#print axioms DiagramSupply.copiedHighChild
