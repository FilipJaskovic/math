import FJ.SetTheory.PartitionPrinciple.Diagrams.Construction.Capacity
import FJ.SetTheory.PartitionPrinciple.Diagrams.Segments
import FJ.SetTheory.PartitionPrinciple.Diagrams.Extension

/-! A typed word is determined by its finite list of marked letters
and its last old arrow. We do not count all subsets of a presentation. -/
namespace DiagramStage.Construction
open ProbeWords Alphabet
noncomputable section

variable {M X : Type 1} [Capacity M] [Alphabet X] {x y : X}

abbrev Edges (G : X → X → Type 1) := Σ u v, G u v

def save : {a b : X} → Word a b → List (Edges (Letter (X:=X))) × Edges (Old (X:=X))
  | x, y, .last p => ([],⟨x,y,p⟩)
  | x, _, @Word.more _ _ _ t _ p w =>
      (⟨x,t,p⟩ :: (save w).1, (save w).2)

theorem recover (w : Word x y) : ∀ v : Word x y, save w = save v → w = v := by
  induction w with
  | last p =>
    rintro (_|_) k
    · simp only [save,Prod.mk.injEq,Sigma.mk.injEq,heq_eq_eq] at k
      cases k.2.2.2
      rfl
    · cases (Prod.mk.inj k).1
  | more p w ih =>
    rintro (_|⟨u,v⟩) k
    · cases (Prod.mk.inj k).1
    simp only [save,Prod.mk.injEq,List.cons.injEq,Sigma.mk.injEq,heq_eq_eq] at k
    obtain ⟨⟨l,r⟩,d⟩ := k
    cases l.2.1
    cases l.2.2
    rw [ih v (Prod.ext r d)]

theorem allWords (h : Size M X) (a : ∀ u v : X, Size M (Old u v))
    (b : ∀ u v : X, Size M (Letter u v)) (x y : X) : Size M (Word x y) :=
  ((h.pair (fun x => h.pair (b x))).list.prod (h.pair (fun x => h.pair (a x)))).via
    save (fun w v => recover w v)

theorem intervals [Laws X] (h : Size M X) (a : ∀ u v : X, Size M (Old u v))
    (b : ∀ u v : X, Size M (Letter u v)) : Size M (Segment X) := by
  apply (h.pair (fun x => h.pair (fun y => (allWords h a b x y).sub Normal))).image
    (fun t => ⟨t.1,t.2.1,t.2.2⟩)
  exact fun z => ⟨⟨z.left,z.right,z.arrow⟩,rfl⟩

end
end DiagramStage.Construction
