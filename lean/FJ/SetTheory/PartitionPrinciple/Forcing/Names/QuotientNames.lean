import FJ.SetTheory.PartitionPrinciple.Forcing.RecordTransport
import FJ.SetTheory.PartitionPrinciple.Forcing.LocalClasses.GraphValues
import FJ.SetTheory.PartitionPrinciple.Forcing.LocalClasses.ChainTests

/-! The actual local quotient with its ground name tokens.
The group H acts through permutations of G fixing the base q. -/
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

structure Fixing (J : Ground D I G) (q : D) (H : Type 1) [Group H] [Action H I]
    [Action H (Above q)] where
  perm : H → G
  fix : ∀ a, J.Fix q (perm a)
  acts : ∀ a (r : Above q), (a • r).val = perm a • r.val
  index : ∀ a (i : I), a • i = perm a • i

namespace Fixing
variable (L : Fixing J q H) (sig : Readout H Ω I κ)

omit [OrderedAction H (Above q)] in
theorem moves (a : H) (u : Ω) :
    Translated (L.perm a) (sig.bit u) (sig.bit (a • u)) := by
  intro i ξ
  rw [← L.index]
  exact sig.covariant _ _ _ _

end Fixing
namespace Rows
variable (R : Rows J κ q)

/-- Keep separate the ground data (chart and codes), and the hypothesis
that each array under consideration meets the specified dense sets. -/
structure Presentation (R : Rows J κ q) (sig : Signals H Ω I κ) (M V A : Type 1)
    (full : D → Prop) [Action H (Above q)] where
  group : Fixing J q H
  chart : Chart J full V A
  natural : chart.Natural
  stable : R.stock.Stable
  cap : J.Intersections q
  wide : Wide J κ full
  resolves : ∀ u, R.Resolves full (sig.bit u)
  sel : Test.Pick (A × V × Bits V κ)
  pack : A × V × Bits V κ → M
  inj : Function.Injective pack

namespace Presentation
variable {R} {sig : Signals H Ω I κ} (p : Presentation R sig M V A full)

def display : Display H Ω (Above q) M where
  localAt u := R.family (sig.bit u) p.cap
  read u := readAt _ p.chart R p.wide (p.resolves u) p.cap p.sel p.pack p.inj
  act a u := byAction p.stable (p.group.fix a) (p.group.moves sig.toReadout a u) a
    (p.group.acts a) p.cap
  keep a u := read_move p.natural p.stable (p.group.fix a) (p.group.moves sig.toReadout a u)
    a (p.group.acts a) p.cap p.wide (p.resolves u) (p.resolves _) p.sel p.pack p.inj

def names : Names p.display (Table J κ) where
  send a := DiagramForcing.send (p.group.perm a)
  means u r t x := ∃ b : R.Rep (sig.bit u) r, b.val = t ∧ Quotient.mk _ b = x
  enough := by
    intro u r x
    induction x using Quotient.inductionOn with | _ b => exact ⟨_,b,rfl,rfl⟩
  acts := by
    intro a u r t x
    let z := p.group.moves sig.toReadout a u
    let h := p.group.fix a
    let e := p.group.acts a r
    constructor
    · rintro ⟨b,k,l⟩
      have v := b.property.back p.stable h z e
      rw [k,←sendMul,Group.left_inv,sendIdent] at v
      refine ⟨⟨t,v⟩,rfl,(p.display.act a u).unique r ?_⟩
      rw [← l]
      apply congrArg (Quotient.mk _)
      exact Subtype.ext k.symm
    rintro ⟨b,rfl,rfl⟩
    exact ⟨⟨_,b.property.move p.stable h z e⟩,rfl,rfl⟩

end Presentation
end Rows
end Ground
end
end DiagramForcing
#print axioms DiagramForcing.Ground.Rows.Presentation.names
