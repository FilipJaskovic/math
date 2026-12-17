import FJ.SetTheory.PartitionPrinciple.Forcing.Ground.ThreeCases
import FJ.SetTheory.PartitionPrinciple.Forcing.Ground.SmallOrdinal
import FJ.SetTheory.PartitionPrinciple.Forcing.OrdinalChoice
import FJ.SetTheory.PartitionPrinciple.Diagrams.Construction.RecordSize

/-! Which binary tests are needed. The copy choices are a single
ground family, independent of the Cohen array. Avoid a quantifier
over families of copies computed in the extension. -/
namespace DiagramForcing
open LiftedProbe (Order)
open LiftedProbe.Order (trans)
open DiagramSelection LocalClasses
noncomputable section

variable {D I G κ : Type 1} [Order D] [Group G] [Action G I] [Action G D] [OrderedAction G D]
variable {J : Ground D I G} {q : D} {g : G} {F F' : I → κ → Bool}

namespace Ground
variable {H Ω M V A : Type 1} {full : D → Prop} [Group H] [Action H Ω] [Action H I]
  [Action H (Above q)] [OrderedAction H (Above q)]

variable {p : D} {K : Type 1} {X : Table J κ}
  {side : Vertex (Above q) → Prop} {ok : D → I → Prop}

structure Choices (J : Ground D I G) {q : D} (p : D) (M K : Type 1)
    (side : Vertex (Above q) → Prop) (ok : D → I → Prop) where
  get : ∀ v, side v → ∀ t i, ok t i → Batch J v p t i (M × K)

def Prepared.choices (h : Prepared J p (M × K) side ok) : Choices J p M K side ok :=
  ⟨fun v e t i a => Classical.choice (h v e t i a)⟩

namespace Choices
variable (Z : Choices J p M K side ok)

def tests (F : I → κ → Bool) :=
  ∀ v (e : side v) (m : Marked J κ) i (a : ok m.dia i),
    Batch.ready (m:=m) (Z.get v e m.dia i a) F

theorem dense (l : DiagramForcing.Ample κ K) (v) (e : side v)
    (m : Marked J κ) (i) (a : ok m.dia i) (n : M) :
    let B := Z.get v e m.dia i a
    let t := Batch.atFace (m:=m) B
    (Marked.restrict t (Marked.bare J κ p)).bits.Dense
      (Copies.starts (t:=t) (B.copies.subgroup n)) :=
  Copies.dense _ l

theorem selected (r : Z.tests F) : Selected J p M K side ok F :=
  fun v e m i a => ⟨Z.get v e m.dia i a,r v e m i a⟩

variable {sig : Readout H Ω I κ} {b : Marked J κ}

omit [OrderedAction H (Above q)] in
theorem available (large : DiagramForcing.Ample κ K)
    (L : Fixing J q H) (base : p ≤ q) (h : Supports p X)
    (positive : b.bits.Dense (Witnessed X ok))
    (through : ∀ u, b.Live (sig.bit u))
    (find : ∀ u, b.bits.Meets (sig.bit u) (Witnessed X ok))
    (copies : ∀ u, Z.tests (sig.bit u)) :
    WideSide (Single.subset L sig (h.up base)) M side :=
  Single.activated large L base h
    (fun u => Witnessed.example (c:=b.bits) (through u) positive (find u))
    (fun u => Z.selected (copies u))

end Choices
end Ground
end
end DiagramForcing

#print axioms DiagramForcing.Ground.Choices.dense
#print axioms DiagramForcing.Ground.Choices.available
#print axioms DiagramStage.Construction.Capacity.large
