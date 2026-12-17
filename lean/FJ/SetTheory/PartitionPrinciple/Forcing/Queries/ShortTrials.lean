import FJ.SetTheory.PartitionPrinciple.Forcing.Queries.ShortPrograms

/-! The other tests ask for copies with a given label,
or for a decision on a pair of tables. -/

namespace DiagramForcing
open LiftedProbe (Order)
open DiagramSelection LocalClasses
open DiagramStage.Construction CountableGround.Closure
noncomputable section
variable {M I κ A X : Type 1}

variable {D G : Type 1} [Order D] [Group G] [Action G I] [Action G D] [OrderedAction G D]
variable {J : Ground D I G} {q p : D}


theorem Small.proof [Capacity M] {r : Prop} {U : r → X → Prop}
    (h : ∀ v, Small M (U v)) : Small M (fun x => ∃ v, U v x) := by
  by_cases u : r
  · exact (h u).under fun _ ⟨_,a⟩ => a
  exact Small.void.under fun _ ⟨v,_⟩ => u v

namespace Ground
variable {H V : Type 1} {full : D → Prop} [Group H] [Action H I]
  [Action H (Above q)] [OrderedAction H (Above q)]
open Arrays Rows.Presentation Language ArrayOrbit LabelQuery
open Query (Short)
variable {Z : Data J p q H κ M V A full} {R : Rows J κ q}

namespace TestBudget
variable [Cuts κ] [Capacity M] (h : TestBudget Z R)
include h

theorem copies {side : Vertex (Above q) → Prop} {ok : D → I → Prop}
    (b : Choices J p M M side ok) :
    Small M (fun P => ∃ v e m i x n, P = b.test (κ:=κ) v e m i x n) :=
  .any h.vertices fun _ => .proof fun _ => .any h.marks fun _ =>
    .any h.points fun _ => .proof fun _ => .any (Size.same M) fun _ => .single _

theorem trials : Small M (Trial Z R) := by
  have a : Small M (fun P => ∃ i j : I, P = Bits.splits (κ:=κ) i j) :=
    .any h.points fun _ => .any h.points fun _ => .single _
  have b : Small M (fun P => ∃ m X, R.stock.allows X ∧ P = R.Project full m X) :=
    .any h.marks fun _ => .restrict h.stock fun _ _ => .single _
  have c := Small.single (M:=M) (Witnessed R.domain Z.near)
  have d := Small.single (M:=M) (Witnessed R.domain Z.far)
  apply (((a.either b).either (c.either d)).either
    ((h.copies Z.lower).either (h.copies Z.upper))).under
  intro P i
  cases i with
  | apart i j => exact .inl (.inl (.inl ⟨i,j,rfl⟩))
  | member m e => exact .inl (.inl (.inr ⟨m,_,e,rfl⟩))
  | near => exact .inl (.inr (.inl rfl))
  | far => exact .inl (.inr (.inr rfl))
  | low v e m i x n => exact .inr (.inl ⟨v,e,m,i,x,n,rfl⟩)
  | high v e m i x n => exact .inr (.inr ⟨v,e,m,i,x,n,rfl⟩)

theorem array : Small M (ArrayTest Z R) :=
  .restrict h.trials fun _ _ => .any h.group fun _ => .single _

theorem tests : Small M (BinaryTests.required Z R) := by
  refine h.array.either (.any h.diagrams (fun r => ?_))
  have t : Small M (fun P => ∃ X, R.stock.allows X ∧
      ∃ Y, R.stock.allows Y ∧ P = distinguishes r.val X Y) :=
    .restrict h.stock fun _ _ => .restrict h.stock fun _ _ => .single _
  exact t.under fun _ ⟨X,Y,e,f,v⟩ => ⟨X,e,Y,f,v⟩

end TestBudget
end Ground
end
end DiagramForcing
#print axioms DiagramForcing.Ground.TestBudget.tests
