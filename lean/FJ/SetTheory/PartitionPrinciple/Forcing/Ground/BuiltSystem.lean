import FJ.SetTheory.PartitionPrinciple.Forcing.Ground.CardinalParameters
import FJ.SetTheory.PartitionPrinciple.Forcing.Ground.ConcreteFibre

/-! A closed instance of the diagram theorem with the indicated
index cardinalities. No assumption on a presentation, indexing order,
arithmetic of the parameters, or table of requests is needed. -/
namespace DiagramStage.Construction.Ordinals
open DiagramForcing Ground
noncomputable section

def S : Setup CodeSize Labels := setup schedule reserve

theorem diagrams : Nonempty (Complete CodeSize) := ⟨S.D⟩

theorem start : ∃ p : S.conditions, p.Full := S.start

theorem prepare (a : Marked S.ground RowLength) (f : a.dia.Full)
    (X : Table S.ground RowLength) (x : Supports (J:=S.ground) a.dia X) :
    ∃ b : Marked S.ground RowLength, a ≤ b ∧ b.dia = a.dia ∧
    ∃ q : S.conditions, q.Full ∧ a.dia.Along q S.D.A.E ∧
    Repeats S.ground CodeSize a.dia q Tile.Full ∧
    ∃ Z : S.payload a.dia q RowLength, Z.choice b.bits X ∧
      Z.near = Final.Near a.dia ∧ Z.far = Final.Far a.dia ∧
      (∀ i, Z.parents.parent i ↔ i.1 = true) ∧
      (∀ (r : Above q) i, S.ground.has r.val i ∧ ¬S.ground.has (Z.window.part r).val i ↔
        ∃ j, r.val.Edge i j ∧ ¬q.contains j) :=
  S.exportData length a f X x

end
end DiagramStage.Construction.Ordinals
open DiagramStage.Construction.Ordinals
#print axioms diagrams
#print axioms start
#print axioms prepare
