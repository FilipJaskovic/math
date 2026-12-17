import FJ.SetTheory.PartitionPrinciple.Forcing.Ground.ExportGround
import FJ.SetTheory.PartitionPrinciple.Forcing.Names.ParentLift
import FJ.SetTheory.PartitionPrinciple.Forcing.Seed

/-! Ground checks for the same order as in Setup.exportData. A fixed
parent has a positive near test regardless of any extra binary data.
The range exclusions and the ordinal choice step also use this order.
-/

namespace DiagramStage.Construction
open LiftedProbe (Order)
open HorizontalProbe (Monoid)
open DiagramStage.System (source endpt root)
open DiagramForcing DiagramSelection LocalClasses
open Ground (Above)
noncomputable section

variable {M N κ : Type 1} [Index M] [Capacity M]


theorem packTwo (M : Type 1) [Capacity M] : Nonempty (Ground.Arrays.Double M) := by
  obtain ⟨f,h⟩ := (Size.nat.under oneBit).prod (Size.same M)
  refine ⟨fun a x => f (a,x PUnit.unit),?_⟩
  intro a b x y e
  obtain ⟨r,w⟩ := Prod.mk.inj (h e)
  exact ⟨r,funext fun ⟨⟩ => w⟩

namespace Setup
open Ground
variable (S : Setup M N) {K : Type 1} {p q : S.conditions} {i j : labels N}

theorem start : ∃ p : S.conditions, p.Full := by
  obtain ⟨p,h,_⟩ := S.fill (fun _ _ => False) (fun h => h.elim)
    (fun h => h.elim) (fun h => h.elim)
  exact ⟨p,h⟩

theorem hit [FitsRows M κ] (a : p.Full) (b : q.Full) (u : p.Along q S.D.A.E)
    {m : Marked S.ground κ} (x : q ≤ m.dia)
    {X : Table S.ground κ} (supp : Supports p X)
    (inhabited : DenseHere m (fun t => ∃ i, (X i).holds t)) :
    DenseHere m (Hit S.ground q X) :=
  uniformMeet S.wide Capacity.large u.below
    (Final.repeats a b u S.D.rich S.D.A.proper) x supp inhabited

theorem atParent {b : Marked S.ground κ} (e : b.dia = p) (m : p.contains j) (k : j.1 = true)
    (Z : S.payload p q κ) (near : Z.near = Final.Near p) (far : Z.far = Final.Far p) :
    let X := fibre S.ground κ j
    Supports p X ∧ Avoids p X Z.far b.bits ∧ b.bits.Dense (Witnessed X Z.near) := by
  rw [near,far]
  exact ⟨fibre_fixed m,fibre_avoids m _,fibre_available Z.wide b e k m S.unit
    S.D.A.proper S.D.spare⟩

variable {a : Marked S.ground κ}

theorem noParentList (f : a.dia.Full) (R : MapTable a K PEmpty.{2}) :
    ¬ (∀ v : Marked S.ground κ, a ≤ v → ∀ i, i.1 = true →
      ∃ d k x, v ≤ d ∧ R.value d k x i) :=
  R.parent f S.unit S.D.A.proper S.D.spare

theorem noFibreList (f : a.dia.Full) (R : MapTable a K PEmpty.{2})
    (k : j.1 = true) (w : a.dia.contains j) :
    ¬ (∀ v : Marked S.ground κ, a ≤ v → ∀ i, v.dia.Edge i j →
      ∃ d l x, v ≤ d ∧ R.value d l x i) :=
  R.fiber f S.unit S.D.A.proper S.D.spare k w

/-- The entries are ground-indexed tuples of individual label names.
This bound does not itself apply to new sequences in an extension. -/
theorem noAll {L : Type 1} (small : Size M L) (f : a.dia.Full) (R : MapTable a K L) :
    ¬ (∀ v : Marked S.ground κ, a ≤ v → ∀ i, i.1 = false →
      ∃ d k x, v ≤ d ∧ (∀ l, (x l).1 = true) ∧ R.value d k x i) :=
  by
    obtain ⟨z,u⟩ := small
    exact R.gap f S.unit S.D.A.proper
      { free := fun b i => S.D.spare.free b (z i)
        typed := fun _ _ => S.D.spare.typed _ _
        injects := fun e => u (S.D.spare.injects e)
        absent := fun _ _ => S.D.spare.absent _ _ }

end Setup
end
end DiagramStage.Construction
open DiagramStage.Construction.Setup
#print axioms start
#print axioms atParent
#print axioms hit
#print axioms noParentList
#print axioms noFibreList
#print axioms noAll
