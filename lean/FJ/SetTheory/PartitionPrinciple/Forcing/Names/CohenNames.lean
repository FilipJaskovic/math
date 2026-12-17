import FJ.SetTheory.PartitionPrinciple.Forcing.Ground.AfterCohen

/-! The action on the cone of Cohen conditions used for the graph names.
The starting array may mention labels on the original support only. -/
namespace DiagramForcing
open LiftedProbe (Order)
open LiftedProbe.Order (trans)
open DiagramSelection LocalClasses
noncomputable section

variable {D I G κ : Type 1} [Order D] [Group G] [Action G I] [Action G D] [OrderedAction G D]
variable {J : Ground D I G} {q : D} {g : G} {F F' : I → κ → Bool}


namespace Bits

def act (g : G) (c : Bits I κ) : Bits I κ :=
  ⟨fun i => c.bit (Inv.inv g • i),c.clear,c.thin.moved g⟩

instance : Action G (Bits I κ) where
  smul := act
  ident c := ext fun i k v => by
    have f := undoAct (1 : G) i
    rw [Action.ident] at f
    change c.bit (Inv.inv (1 : G) • i) k v ↔ _
    rw [f]
  compose a b c := ext fun i k v => by
    have f := undoAct (a*b) i
    rw [Action.compose] at f
    have w := actInjective a (f.trans (undoAct a i).symm)
    have h := actInjective b (w.trans (undoAct b _).symm)
    change c.bit (Inv.inv (a*b) • i) k v ↔ c.bit (Inv.inv b • (Inv.inv a • i)) k v
    rw [h]

theorem shifted (g : G) (c : Bits I κ) (i k v) :
    (g • c).bit (g • i) k v ↔ c.bit i k v := by
  change c.bit (Inv.inv g • (g • i)) k v ↔ _
  rw [cancelAct]

theorem shiftExtends (g : G) {c d : Bits I κ} (e : c.Extends d) : (g • c).Extends (g • d) :=
  fun _ _ _ h => e _ _ _ h

theorem shiftRead {Ω : Type 1} [Action G Ω] (sig : Readout G Ω I κ) (g : G)
    (c : Bits I κ) (u : Ω) :
    (g • c).Read (sig.bit (g • u)) ↔ c.Read (sig.bit u) := by
  constructor
  · intro e i k b h
    rw [← sig.covariant g]
    exact e _ _ _ ((shifted ..).mpr h)
  · intro e i k b h
    have w := sig.covariant g u (Inv.inv g • i) k
    rw [undoAct] at w
    exact w.trans (e _ _ _ h)

end Bits

structure Basis (G I κ : Type 1) [Group G] [Action G I] where
  base : Bits I κ
  fixed : ∀ g : G, g • base = base

namespace Basis
variable (B : Basis G I κ)

def Below := {c // B.base.Extends c}

instance : Action G B.Below where
  smul g c := ⟨g • c.val,by simpa only [B.fixed] using Bits.shiftExtends g c.property⟩
  ident _ := Subtype.ext (Action.ident (G:=G) _)
  compose g h _ := Subtype.ext (Action.compose g h _)

def through {Ω : Type 1} [Action G Ω] (sig : Readout G Ω I κ) : Through G Ω B.Below where
  has u c := c.val.Read (sig.bit u)
  moves g u c := Bits.shiftRead sig g c.val u

end Basis


namespace Ground
variable {H Ω M V A : Type 1} {full : D → Prop} [Group H] [Action H Ω] [Action H I]
  [Action H (Above q)] [OrderedAction H (Above q)]
variable {p : D}


def Data.basis (Z : Data J p q H κ M V A full) {a : Marked J κ}
    (base : a.dia = p) : Basis H I κ where
  base := a.bits
  fixed g := by
    have keeps (x : H) {i k b} (h : a.bit i k b) : x • i = i := by
      rw [Z.pos.fix.index]
      exact Z.pos.fix.fix x _ (J.mono (base ▸ Z.over : a.dia ≤ q) (a.covered h))
    apply Bits.ext
    intro i k b
    change a.bit (Inv.inv g • i) k b ↔ a.bit i k b
    constructor
    · intro h
      have f := keeps g h
      rw [undoAct] at f
      rwa [← f] at h
    · intro h
      rwa [keeps (Inv.inv g) h]

end Ground
end
end DiagramForcing
#print axioms DiagramForcing.Basis.through
#print axioms DiagramForcing.Ground.Data.basis
