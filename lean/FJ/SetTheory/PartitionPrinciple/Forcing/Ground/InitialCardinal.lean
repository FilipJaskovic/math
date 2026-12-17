import FJ.SetTheory.PartitionPrinciple.Forcing.Ground.InitialOrder

/-! The initial ordinal of an arbitrary ground cardinality, including
singular limits. Cut the wellorder of P(A) just before its first
point whose strict predecessors admit an injection of A. -/

namespace DiagramStage.Construction
open Zermelo
noncomputable section
variable {A : Type 1}

structure FirstCut (A : Type 1) (i : A → Prop) : Prop where
  contains : Size (Prior earlier i) A
  fits : Size A (Prior earlier i)
  small : ∀ j, earlier j i → ¬Size (Prior earlier j) A

theorem hasCut (A : Type 1) : ∃ i, FirstCut A i := by
  have hit : ∃ i : A → Prop, Size (Prior earlier i) A :=
    Classical.byContradiction fun h => noPower A (indexInto earlier wf line
      fun i w => h ⟨i,w⟩)
  obtain ⟨i,u,l⟩ := first _ hit
  let r (a b : Prior earlier i) := earlier a.val b.val
  refine ⟨i,u,indexInto r (InvImage.wf Subtype.val wf) ?_ ?_,l⟩
  · intro a b
    exact (line a.val b.val).imp_right fun g => g.imp_left Subtype.ext
  intro a b
  apply l a.val a.property
  refine Size.under ?_ b
  exact (Size.same (Prior earlier a.val)).via
    (fun x : Prior r a => ⟨x.val.val,x.property⟩)
    (fun _ _ e => Subtype.ext (Subtype.ext (congrArg (fun i : Prior earlier a.val => i.val) e)))

def initialPoint (A : Type 1) := Classical.choose (hasCut A)

theorem initialPoint_spec (A : Type 1) : FirstCut A (initialPoint A) :=
  Classical.choose_spec (hasCut A)

end
end DiagramStage.Construction
