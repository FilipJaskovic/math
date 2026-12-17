import FJ.SetTheory.PartitionPrinciple.Forcing.Ground.FirstGround
import FJ.SetTheory.PartitionPrinciple.Models.CountableGround.ClosureRules

/-! Local size estimates. Below a single tile, the contraction
arrow determines its source. A vertex there is determined by the
sequence of contractions on any cofinal path. -/

namespace DiagramStage.Construction
open LiftedProbe (Order)
open HorizontalProbe (Monoid)
open DiagramStage.System (source endpt root)
open DiagramForcing DiagramSelection LocalClasses
open Ground (Above)
noncomputable section

variable {M N κ : Type 1} [Index M] [Capacity M]

open CountableGround.Closure
namespace Setup
variable {spec : Stage M → Prop} {S : Setup M N spec}
namespace Suborder

variable (q t : S.conditions)

omit [Capacity M] in
theorem below : Size M {r : S.conditions // r ≤ t} := by
  apply S.D.A.highBound.via (fun r => Classical.choose r.property)
  intro a b e
  have u := Classical.choose_spec a.property
  have v := Classical.choose_spec b.property
  dsimp only at e
  rw [e] at u
  exact Subtype.ext (u.sameSource v)

omit [Capacity M] in
theorem belowAt : Size M {r : Above q // r.val ≤ t} :=
  (below t).via (fun r => ⟨r.val.val,r.property⟩)
    (fun _ _ h => Subtype.ext (Above.ext (congrArg Subtype.val h)))

abbrev At (q t : S.conditions) := {v : Vertex (Above q) // v.root.val = t}

omit [Capacity M] in
theorem verticesEq {D : Type 1} [Order D] {v w : Vertex D}
    (r : v.root = w.root) (h : ∀ x, v.has x ↔ w.has x) : v = w := by
  have e := funext fun i => propext (h i)
  cases v; cases w; simp_all only

theorem here : Size M (At q t) := by
  let L (v : At q t) := Classical.choice (listing S.D.gauge v.val)
  let A (v : At q t) (n : Nat) := ((L v).path.step n).root
  have b (v : At q t) (n) : (A v n).val ≤ t := by
    rw [← v.property]
    exact ((L v).path.here n).below
  apply ((belowAt q t).seq).via (fun v n => ⟨A v n,b v n⟩)
  intro v w e
  have h (n) : A v n = A w n := congrArg Subtype.val (congrFun e n)
  apply Subtype.ext
  have r : v.val.root = w.val.root := Above.ext (v.property.trans w.property.symm)
  apply verticesEq r
  intro x
  constructor
  · intro u
    obtain ⟨n,(k : A v n ≤ x)⟩ := (L v).path.covers _ u
    rw [h] at k
    exact w.val.up ((L w).path.here n).covers k (r ▸ v.val.inside u)
  intro u
  obtain ⟨n,(k : A w n ≤ x)⟩ := (L w).path.covers _ u
  rw [← h] at k
  exact v.val.up ((L v).path.here n).covers k (r.symm ▸ w.val.inside u)

theorem inside : Size M {i : labels N // t.contains i} := by
  apply S.slotSize.via (fun i => Classical.choose i.property)
  intro a b e
  have u := Classical.choose_spec a.property
  have v := Classical.choose_spec b.property
  dsimp only at e
  rw [e] at u
  exact Subtype.ext (t.single u v)

end Suborder
end Setup
end
end DiagramStage.Construction
