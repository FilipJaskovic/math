import FJ.SetTheory.PartitionPrinciple.Forcing.Queries.ShortPatterns

/-! Bounds for the class tables, the entries labelled by individual
points, and the instructions for the selected paths. -/

namespace DiagramForcing
open LiftedProbe (Order)
open DiagramSelection LocalClasses
open DiagramStage.Construction CountableGround.Closure
noncomputable section
variable {M I κ A X : Type 1}

variable {D G : Type 1} [Order D] [Group G] [Action G I] [Action G D] [OrderedAction G D]
variable {J : Ground D I G} {q p : D}

namespace Ground
variable {H V : Type 1} {full : D → Prop} [Group H] [Action H I]
  [Action H (Above q)] [OrderedAction H (Above q)]
open Arrays Rows.Presentation Language ArrayOrbit LabelQuery
open Query (Short)
variable {Z : Data J p q H κ M V A full} {R : Rows J κ q}

structure TestBudget [Cuts κ] (Z : Data J p q H κ M V A full) (R : Rows J κ q) : Prop where
  cuts : CutSize M κ
  diagrams : Size M (Above q)
  points : Size M I
  group : Size M H
  vertices : Size M (Vertex (Above q))
  rows : Size M (A × V × Bits V κ)
  marks : Size M (Marked J κ)
  stock : Size M (Subtype R.stock.allows)

namespace TestBudget
variable [Cuts κ] [Capacity M] (h : TestBudget Z R) (k : Rules Z)
include h

theorem recipe : Little k.recipe where
  pos := h.diagrams
  vertices := h.vertices
  route _ _ _ := by
    have sm (w : Vertex (Above q)) : Size M (w.stab H).Elem :=
      h.group.via PartGroup.Elem.val (fun _ _ x => PartGroup.Elem.ext x)
    exact .any (sm _) (fun _ => (h.cuts.selectorShort (sm _)).both .fact)

theorem sees {d : D} {v : Value (Marked J κ)} : Short M (seeing d v) :=
  .any h.marks (fun _ => .both .atom .fact)

theorem parents : Brief (parentBook Z) where
  allowed := h.points.sub _
  links _ _ _ _ := .both .fact .fact
  stamps _ _ _ := .both .fact .fact

theorem union : Brief (allBook Z) where
  allowed := h.points.sub _
  links _ _ _ _ := .both .fact .fact
  stamps _ _ _ := .both .fact .fact

theorem point : Brief (subset Z.pos R.domain) where
  allowed := h.points.sub _
  links _ _ _ _ := (h.sees.both .fact).both .fact
  stamps _ _ _ := (h.sees.both .fact).both .fact

open ClassQuery

theorem lives {r : Above q} {w : Table J κ} : Short M (live R r w) :=
  h.sees.both .fact

theorem relates {r s : Above q} {v w : Table J κ} : Short M (link R s r v w) :=
  (h.lives.both h.lives).both (h.sees.both .fact)

theorem classes : Brief (k.classes R) where
  allowed := h.stock
  links _ _ _ _ := h.relates
  stamps _ _ _ := by
    refine h.lives.both (.any h.rows (fun _ => .both (.first h.rows (fun _ => ?_)) .fact))
    exact .any h.stock (fun _ => h.relates.both (.any h.marks (fun _ => .both .atom .fact)))

end TestBudget
end Ground
end
end DiagramForcing
#print axioms DiagramForcing.Ground.TestBudget.classes
