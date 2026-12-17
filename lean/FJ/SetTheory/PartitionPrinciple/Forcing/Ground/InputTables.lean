import FJ.SetTheory.PartitionPrinciple.Forcing.Names.OldTables
import FJ.SetTheory.PartitionPrinciple.Forcing.Ground.SupportBounds

/-! Start with the two membership tests for a symmetric subset
and relation, and a condition in the whole product. Both support
changes are made without an assumption about a chosen generic. -/

namespace DiagramStage.Construction
open LiftedProbe (Order)
open HorizontalProbe (Monoid)
open DiagramStage.System (source endpt root)
open DiagramForcing DiagramSelection LocalClasses
open Ground (Above)
noncomputable section

variable {M N κ : Type 1} [Index M] [Capacity M]


namespace Setup
open Ground
variable {S : Setup M N} {m : Membership S.ground κ}

def hasSupport (m : Membership S.ground κ) :=
  ∃ U : labels N → Prop, Size M (Subtype U) ∧ ∀ g, Pins U g → m.agrees g

def childrenOnly (m : Membership S.ground κ) :=
  ∀ i w, (m.X i).holds w → i.1 = false

/-- A complete plan for the two diagram supports, extending the
starting product condition. -/
structure PreparedInput (m : Membership S.ground κ) (c : Bits (labels N) κ)
    (d : S.conditions) where
  a : Marked S.ground κ
  prev : d ≤ a.dia
  bits : a.bits = c
  base : ∀ g, S.ground.Fix a.dia g → m.agrees g
  both : Both a (m.original base)

namespace PreparedInput
variable {c : Bits (labels N) κ} {d : S.conditions} (e : PreparedInput m c d)

theorem later : d ≤ e.both.last.dia ∧ c.Extends e.both.last.bits := by
  have t := e.both.strengthens
  exact ⟨Order.trans e.prev t.dia,Eq.mp (congrArg
    (fun w : Bits (labels N) κ => w.Extends e.both.last.bits) e.bits) (fun _ _ _ h => t.data h)⟩

theorem covers (h : childrenOnly m) :
    e.both.main.allChildren e.both.firstRows.domain :=
  e.both.childTest h

theorem stable : e.both.firstRows.stock.Stable ∧ e.both.singleFibre.stock.Stable :=
  ⟨(ListOfTables.all S.ground κ).stable,(ListOfTables.all S.ground κ).stable⟩

theorem existsAt (h : hasSupport m) (size : Size M κ) (c : Bits (labels N) κ)
    (d : S.conditions) : Nonempty (PreparedInput m c d) := by
  obtain ⟨U,l,f⟩ := h
  letI := size.fitsRows
  obtain ⟨a,v,t,u,k⟩ := S.addBits d c l
  have base : ∀ g, S.ground.Fix a.dia g → m.agrees g :=
    fun g z => f g fun i j => z i (k i j)
  obtain ⟨b⟩ := chooseBoth size u (m.original base)
  exact ⟨a,v,t,base,b⟩

end PreparedInput

theorem faithful (g h : permutations N) (e : ∀ i : labels N, g • i = h • i) :
    g = h := Perm.ext e

theorem allFixers {q : S.conditions} (k : Fixing S.ground q (S.group q))
    (g : permutations N) (h : S.ground.Fix q g) :
    ∃ x, k.perm x = g := by
  let x : S.group q := ⟨g,h⟩
  exact ⟨x,faithful _ _ (fun i => (k.index x i).symm)⟩

end Setup

theorem Ordinals.onNames {m : Ground.Membership Ordinals.S.ground RowLength}
    (h : Setup.hasSupport m) (c : Bits (Setup.labels Labels) RowLength)
    (d : Ordinals.S.conditions) : Nonempty (Setup.PreparedInput m c d) :=
  Setup.PreparedInput.existsAt h Ordinals.length c d

end
end DiagramStage.Construction
open DiagramStage.Construction
#print axioms Ordinals.onNames
#print axioms Setup.PreparedInput.covers
#print axioms Setup.PreparedInput.later
#print axioms Setup.allFixers
