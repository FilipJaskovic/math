import FJ.SetTheory.PartitionPrinciple.Models.Selection.SelectedPair
import FJ.SetTheory.PartitionPrinciple.Forcing.Ground.ChooseOrders
import FJ.SetTheory.PartitionPrinciple.Forcing.LocalClasses.InventoryBinary
import FJ.SetTheory.PartitionPrinciple.Forcing.Queries.ParentQueries

/-! Use the same two kinds of binary tests on the chosen order.
The parent is arbitrary. The comparison tests start at an arbitrary
pair of binary and diagram conditions. -/

namespace DiagramStage.Construction
open LiftedProbe (Order)
open HorizontalProbe (Monoid)
open DiagramStage.System (source endpt root)
open DiagramForcing DiagramSelection LocalClasses
open Ground (Above)
noncomputable section

variable {M N κ : Type 1} [Index M]

open CountableGround.Closure
namespace Setup
variable {S : Setup M N}
namespace Suborder

namespace Frame
variable {R : Frame S}

variable {q : R.D} {r s : Above q} {v w : Vertex (Above q)}

open Ground
variable [Capacity M] {p : R.D}

open Ground.Arrays
variable {i j : R.I} {a : Marked R.ground κ}

variable {c : Bits R.I κ} {m : Membership R.ground κ}

structure Parent (j : R.I) (p : R.D) (c : Bits R.I κ) where
  a : Marked R.ground κ
  prev : p ≤ a.dia
  bits : a.bits = c
  original : Full a.dia
  held : R.ground.has a.dia j
  side : j.1 = true
  q : R.D
  placed : Along a.dia q
  full : Full q
  length : Size M κ

theorem atParent (side : j.1 = true)
    (size : Size M κ) (c : Bits R.I κ) (p : R.D) :
    Nonempty (Parent j p c) := by
  letI := size.fitsRows
  obtain ⟨a,d,b,f,_,u⟩ := start p p c (some j)
  obtain ⟨q,v,w⟩ := next f
  exact ⟨a,d,b,f,u _ rfl,side,q,v,w,size⟩

def orders [Cuts κ] (Z : payload p q κ) : Rules Z where
  cut := Classical.choice (wellorderGround _)
  patterns := Classical.choice (wellorderGround _)
  stabilizers _ := Classical.choice (wellorderGround _)
  records := Classical.choice (wellorderGround _)
  codes := Classical.choice (wellorderGround _)
  lt := S.o.initialCodes.lt
  wf := S.o.initialCodes.wf
  line := S.o.initialCodes.line
  bound := S.o.initialCodes.bound
  twice := twice M

namespace Parent
variable (b : Parent j p c)

def sets : payload b.a.dia b.q κ := data b.original b.full b.placed b.length

theorem later : p ≤ b.q := Order.trans b.prev (Tile.Along.below b.placed)
def list := column κ b.held (Tile.Along.below b.placed)
variable [Cuts κ]

def rules : Rules b.sets := orders _
def binary := b.rules.forFibre b.list (two M)
def inventory := b.rules.inventory b.list (a:=b.a) rfl (two M) (region b.q j)

theorem dense {P} (h : b.binary P) (u : Bits R.I κ) : u.Dense P :=
  b.rules.forFibre_dense _ _ h u

theorem pass {F : R.I → κ → Bool} (live : c.Read F)
    (gen : ∀ P, b.binary P → ∃ d, d.Read F ∧ P d)
    (v : DiagramForcing.Ample κ κ) :
    Function.Injective F ∧ b.inventory.Passed F := by
  letI := b.length.fitsRows
  rw [← b.bits] at live
  obtain ⟨x,y⟩ := Frame.exact (κ:=κ) b.q j
  exact b.rules.collect b.list (a:=b.a) rfl (two M) (region b.q j) two_inj
    (fixedFibre b.held) (avoids b.held _) (available (a:=b.a) b.held b.side)
    x y gen live v Capacity.large

end Parent

namespace Pair
variable (s : Pair m p c) [Cuts κ]
def firstRules : Rules s.outer := orders _
def secondRules : Rules s.inner := orders _
def binary := Alongside.binary (R:=s.left) (R':=s.right) s.firstRules s.secondRules

def inventory := s.both.inventory (s.firstRules.mainClauses s.left s.both.start)
    (s.secondRules.goIn s.right s.both.openAt) s.names

theorem dense {P} (h : s.binary P) (u : Bits R.I κ) : u.Dense P :=
  Alongside.dense (R:=s.left) (R':=s.right) s.firstRules s.secondRules h u

theorem pass {F : R.I → κ → Bool} (live : s.a.bits.Read F)
    (gen : ∀ P, s.binary P → ∃ d, d.Read F ∧ P d)
    (v : DiagramForcing.Ample κ κ) :
    Function.Injective F ∧ ∃ L D, s.inventory.Passed F L D :=
  letI := s.size.fitsRows
  s.both.pass s.names s.firstRules s.secondRules gen live v Capacity.large
end Pair
end Frame
end Suborder
end Setup
end
end DiagramStage.Construction
#print axioms DiagramStage.Construction.Setup.Suborder.Frame.Parent.pass
#print axioms DiagramStage.Construction.Setup.Suborder.Frame.Pair.pass
