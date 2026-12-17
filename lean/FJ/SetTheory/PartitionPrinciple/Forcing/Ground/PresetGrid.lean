import FJ.SetTheory.PartitionPrinciple.Models.CountableGround.ExternalModel
import FJ.SetTheory.PartitionPrinciple.Forcing.Ground.BookGround
import FJ.SetTheory.PartitionPrinciple.Forcing.Ground.DemandGround
import FJ.SetTheory.PartitionPrinciple.Forcing.Ground.RosterGround

/-! The original marked order and its basis. In the ground we use
the schedule of all dense sets on each of the three orders. Only
their old members are retained in the external construction. -/

namespace DiagramStage.Construction
open LiftedProbe (Order)
open HorizontalProbe (Monoid)
open DiagramStage.System (source endpt root)
open DiagramForcing DiagramSelection LocalClasses
open Ground (Above)
noncomputable section

variable {M N κ : Type 1} [Index M] [Capacity M]


open SymmetricTree Tree
namespace Setup
variable {S : Setup M N} {C : Type 1} [Action (permutations N) C]

open ProductName SymmetricTree.Name
namespace Families

open CountableGround Material.Evidence
variable (S : Setup M N) (κ : Type 1) [FitsRows M κ]


theorem inhabited : Nonempty S.conditions := by
  obtain ⟨p,_⟩ := S.fill (fun _ _ => False) (by nofun) (by nofun) (by nofun)
  exact ⟨p⟩

def grid : Grid S.conditions (labels N) κ (Marked S.ground κ) (Bits (labels N) κ) where
  bit := id
  mark := ProductName.mark
  initialD := Classical.choice (inhabited S)
  initialK := emptyBits _ _
  old p := ⟨p.bits,rfl⟩
  order := mark_le
  wide k t := mark_dense S.wide ⟨k,t⟩
  compatible := by
    intro c e h
    let r : Bits (labels N) κ :=
      { bit := fun i j v => c.bit i j v ∨ e.bit i j v
        thin := c.thin.union e.thin
        clear := by
          rintro i j v w (a|a) (b|b)
          · exact c.clear a b
          · exact h i j v w a b
          · exact (h i j w v b a).symm
          · exact e.clear a b }
    exact ⟨r,fun _ _ _ a => .inl a,fun _ _ _ a => .inr a⟩
  merge := by
    intro p q t a b h
    have w : Marked.Agree p q := fun x y => h _ _ _ _ x y
    have r := Marked.mergeBoth a b w
    exact ⟨_,r.1,r.2,rfl,fun _ _ _ y => y⟩

abbrev library := scope M N (S.Forcing κ)
abbrev checks := Schedule.all (Marked S.ground κ) (· ≤ ·)
abbrev appearances := Schedule.all S.conditions (· ≤ ·)

theorem supportsModel :
    (library S κ).Adequate (grid S κ).basis (grid S κ).mark :=
  adequate S κ


theorem decision {X : Type 1} [Order X] (W : X → Prop) :
    Grid.records (Schedule.all X (· ≤ ·)) W :=
  fun p => Basis.dense_test p W p Order.rfl

theorem basic :
    Grid.Original (grid S κ) (checks S κ) (library S κ) where
  live p := ⟨p,Order.rfl,trivial⟩
  guards := by
    intro ι s x h i c e
    exact ⟨⟨c.bits,rfl⟩,decision _⟩
  members := fun _ _ _ _ => decision _
  equal := fun _ _ _ _ => decision _
  ask := fun _ _ => decision _

omit [FitsRows M κ] in
theorem included :
    ∀ A, Grid.hasLabels (library S κ) A := by
  intro A i
  obtain ⟨q⟩ := inhabited S
  obtain ⟨p,_,_,l⟩ := ParentGraph.dense S i q q Order.rfl
  exact index_sym (S:=S) A i ⟨p,l⟩

end Families
end Setup
end
end DiagramStage.Construction
open DiagramStage.Construction.Setup.Families

#print axioms supportsModel
#print axioms basic
#print axioms included
