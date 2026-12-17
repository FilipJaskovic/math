import FJ.SetTheory.PartitionPrinciple.Forcing.Names.JointTests

/-! In the ground, supply all the fixed data for the simultaneous
test of the two extensions, including the named permutation subgroups
and the fact that the same binary condition works on both supports. -/

namespace DiagramStage.Construction
open LiftedProbe (Order)
open HorizontalProbe (Monoid)
open DiagramStage.System (source endpt root)
open DiagramForcing DiagramSelection LocalClasses
open Ground (Above)
noncomputable section

variable {M N κ : Type 1} [Index M] [Capacity M]


open Ground
namespace Setup.PreparedInput
variable {S : Setup M N} {m : Membership S.ground κ} {c : Bits (labels N) κ}
  {d : S.conditions} (e : PreparedInput m c d)

theorem together (h : childrenOnly m) :
    Alongside e.both.main e.both.firstRows e.both.b e.both.next e.both.singleFibre
      e.both.inMiddle e.both.extraFibre where
  start := e.both.same
  openAt := rfl
  keep := rfl
  shift := Order.trans e.both.qr e.both.rt
  stable := e.stable.1
  fixed := (m.original e.base).fixed
  children := e.covers h
  split := e.both.split
  fixed' := e.both.fixedData.1
  none := e.both.fixedData.2.1
  yes := e.both.fixedData.2.2
  exact := e.both.extraRecord.1
  decided := e.both.extraRecord.2
  link := e.both.connection
  faithful := faithful

theorem starts : d ≤ e.both.t ∧ c.Extends e.both.b.bits := e.later

theorem small :
    Size M (Subtype e.both.q.contains) ∧ Size M (Subtype e.both.t.contains) :=
  ⟨S.site _,S.site _⟩

theorem mainFix (g : permutations N) (h : Pins e.both.q.contains g) :
    ∃ v, e.both.main.pos.fix.perm v = g := allFixers _ g h

theorem laterFix (g : permutations N) (h : Pins e.both.t.contains g) :
    ∃ v, e.both.next.pos.fix.perm v = g := allFixers _ g h

end Setup.PreparedInput

namespace Ordinals
open Setup
theorem beginAt {m : Membership S.ground RowLength} (h : hasSupport m) (v : childrenOnly m)
    (c : Bits (labels Labels) RowLength) (d : S.conditions) :
    ∃ e : PreparedInput m c d, d ≤ e.both.t ∧ c.Extends e.both.b.bits ∧
      Alongside e.both.main e.both.firstRows e.both.b e.both.next e.both.singleFibre
        e.both.inMiddle e.both.extraFibre ∧
      Nonempty (Rules e.both.main) ∧ Nonempty (Rules e.both.next) := by
  obtain ⟨e⟩ := onNames h c d
  exact ⟨e,e.starts.1,e.starts.2,e.together v,⟨orders _⟩,⟨orders _⟩⟩

end Ordinals
end
end DiagramStage.Construction
#print axioms DiagramStage.Construction.Ordinals.beginAt
