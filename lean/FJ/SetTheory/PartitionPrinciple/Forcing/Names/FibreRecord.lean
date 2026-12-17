import FJ.SetTheory.PartitionPrinciple.Forcing.Ground.BothSupports
import FJ.SetTheory.PartitionPrinciple.Forcing.Names.FreezeBridge
import FJ.SetTheory.PartitionPrinciple.Forcing.LocalClasses.FrozenFibre

/-!
The support comparison used in the final stage is fixed in the ground.
Reading the second table through any array gives the same placement
test, as the fibre of a named parent depends only on diagram positions.
-/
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
variable {p : D}


variable {Z : Data J p q H κ M V A full} {R : Rows J κ q} {a : Marked J κ}
  {u : Ω} {d : Cone (Above q)}
namespace Arrays
open Rows.Presentation
variable (U : Arrays Z R a Ω)

def recorded (J : Ground D I G) (X : Table J κ) (f : Above q → I → Prop) :=
  ∀ r i, f r i ↔ J.has r.val i ∧
    ∀ m : Marked J κ, m.dia = r.val → (X i).holds m

/-- On the indices present in the placement, the test does not
depend on its binary condition. -/
def determined (J : Ground D I G) (X : Table J κ) :=
  ∀ (m n : Marked J κ) i, m.dia = n.dia → J.has m.dia i →
    (X i).holds m → (X i).holds n

theorem inDomain_eq (u : Ω) {f : Above q → I → Prop}
    (b : recorded J R.domain f) (z : determined J R.domain) :
    U.inDomain u = f := by
  funext r i
  apply propext
  rw [b r i]
  constructor
  · rintro ⟨h,m,e,_,k⟩
    exact ⟨h,fun n l => z m n i (e.trans l.symm) (e.symm ▸ h) k⟩
  rintro ⟨h,k⟩
  exact ⟨h,Marked.bare J κ r.val,rfl,fun _ _ _ x => x.elim,k _ rfl⟩

end Arrays
end Ground
end
end DiagramForcing

namespace DiagramStage.Construction
open LiftedProbe (Order)
open HorizontalProbe (Monoid)
open DiagramStage.System (source endpt root)
open DiagramForcing DiagramSelection LocalClasses
open Ground (Above)
noncomputable section

variable {M N κ : Type 1} [Index M] [Capacity M]

namespace Setup.Both
open Ground Arrays
variable {S : Setup M N} {a : Marked S.ground κ}
  {R : Rows S.ground κ a.dia} (b : Both a R)

def old (r : Above b.t) : Above b.q :=
  Cone.aboveAt (Order.trans b.qr b.rt) r

def extraFibre (r : Above b.t) (i : labels N) := r.val.Edge i b.j

theorem connection :
    FibreLink b.old (fun r i => r.val.contains i)
      (inParents b.main) (inOuter b.main) (inParents b.next) b.extraFibre where
  before _ i h := ⟨h.1,(b.marks i).mpr ((b.marks' i).mp h.2)⟩
  after _ _ i x h := ⟨h,(b.marks' i).mpr ((b.marks i).mp x.2)⟩
  apart _ t i p o := o.2 (b.main.parents.retained t i o.1 p.2)
  additional t i k := (b.flag (b.old t) i).mpr ⟨_,k,b.added⟩

theorem extraRecord :
    recorded S.ground b.singleFibre.domain b.extraFibre ∧
    determined S.ground b.singleFibre.domain := by
  constructor
  · intro r i
    constructor
    · intro h
      refine ⟨Tile.Edge.source h,?_⟩
      intro m e
      apply fibre_holds
      rw [e]
      exact h
    rintro ⟨x,k⟩
    exact fibre_read (k (Marked.bare _ _ r.val) rfl) x
  intro m n i e h u
  apply fibre_holds
  rw [← e]
  exact fibre_read u h

def index (i : labels N) (h : S.ground.has a.dia i) :=
  b.main.pos.pos ⟨_,Order.rfl⟩ i (S.ground.mono b.main.over h)

theorem different (i j : labels N) (h k) :
    b.index i h = b.index j k → i = j := b.main.pos.inj _ i j _ _

end Setup.Both
end
end DiagramStage.Construction
open DiagramStage.Construction.Setup.Both
#print axioms connection
#print axioms extraRecord
#print axioms different
