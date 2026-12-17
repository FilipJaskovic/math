import FJ.SetTheory.PartitionPrinciple.Forcing.Queries.ShortBooks

/-! Count each of the clause tests, using only the admitted
arguments in the class comparisons. -/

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

namespace TestBudget
variable [Cuts κ] [Capacity M] (h : TestBudget Z R) (k : Rules Z)
include h

theorem program {W : Type 1} {C : Program I κ (Above q) W}
    {allowed : Above q → W → Prop} (u : ∀ r, Size M (Subtype (allowed r)))
    (b : ∀ r w i, Short M (C r w i)) : Small M (Program.required (H:=H) C allowed) := by
  refine Small.any h.diagrams (fun r => Small.restrict (u r) (fun w _ =>
    Small.any h.points (fun i => ?_)))
  exact (b r w i).asks (fun _ => Small.any h.group (fun _ => Small.single _))

theorem tagged {K E : Type 1} {pack : K → (E → M) → M} {entry : Above q → I → Prop}
    (s : Size M K) (b : Size Nat E) :
    Brief (κ:=κ) (LabelQuery.tagged pack Z.pos entry) where
  allowed := ((s.prod (h.points.family b)).via
    (fun x : Packet K E I => (x.tag,x.data))
    (fun x y e => by cases x; cases y; cases e; rfl)).sub _
  links _ _ _ _ := .both .fact .fact
  stamps _ _ _ := .both .fact .fact

theorem fromLabel {W : Type 1} {b : Book I κ (Above q) W M} {d : Book I κ (Above q) I M}
    (x : Brief b) (y : Brief d) (a : ∀ w, b.allow w) :
    Small M (Program.required (H:=H) (k.recipe.assign b d) (fun _ _ => True)) :=
  h.program (fun _ => Size.less x.allowed (fun _ _ => a _))
    (fun _ _ _ => x.assign y (h.recipe k) ..)

theorem fromClass {d : Book I κ (Above q) I M} (y : Brief d) :
    Small M (Program.required (H:=H) (k.recipe.assign (k.classes R) d)
      (Fixing.admit R.stock)) :=
  h.program (fun _ => Size.less h.stock (fun _ z => z.1))
    (fun _ _ _ => (h.classes k).assign y (h.recipe k) ..)

theorem forIn : Small M (k.inTests R) := h.fromLabel k h.parents h.point (fun _ => trivial)

omit h [Capacity M] [Cuts κ] in
theorem shortUnit : Size Nat PUnit.{2} := ⟨fun _ => 0,fun _ _ _ => Subsingleton.elim ..⟩

omit h [Capacity M] [Cuts κ] in
theorem shortBool : Size Nat DiagramForcing.Two := ⟨fun b => match b with | .hi => 0 | .lo => 1,by
  rintro (_|_) (_|_) h <;> first | rfl | cases h⟩

theorem main : Small M (k.mainTests R) :=
  (h.fromClass k h.parents).either ((h.forIn k).either
    ((h.fromClass k h.union).either
      (h.fromLabel k (h.tagged (Size.nat.under shortBool) shortUnit) h.point (fun _ => trivial))))

theorem forColumns (pack : PUnit.{2} → (DiagramForcing.Two → M) → M) : Small M (k.fibreTests R pack) :=
  (h.forIn k).either ((h.fromLabel k h.point h.parents (fun _ => trivial)).either
    (h.fromLabel k (h.tagged (Size.nat.under shortUnit) shortBool) h.parents
      (fun _ => trivial)))
end TestBudget
end Ground
end
end DiagramForcing
#print axioms DiagramForcing.Ground.TestBudget.main
#print axioms DiagramForcing.Ground.TestBudget.forColumns
