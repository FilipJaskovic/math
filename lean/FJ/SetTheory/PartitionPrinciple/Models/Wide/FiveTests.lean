import FJ.SetTheory.PartitionPrinciple.Models.Wide.OpenInjection
import FJ.SetTheory.PartitionPrinciple.Models.Full.OrbitBound

/-! Specialize the open comparisons to the two alternatives in which
the domain is large. The bounded case needs no class identifiers. -/
namespace DiagramStage.Construction
open LiftedProbe (Order)
open HorizontalProbe (Monoid)
open DiagramStage.System (source endpt root)
open DiagramForcing DiagramSelection LocalClasses
open Ground (Above)
noncomputable section

variable [ArraySize] {μ N : Type 1} [Index μ] [Columns μ]

open CountableGround.Closure
namespace Setup
variable {S : Setup μ N}
namespace Suborder

namespace Frame
variable {R : Frame S}


open CountableGround Event SymmetricTree Tree Name Event.Stage
open ProductName SymmetricTree.Stock
variable {e : State R.D R.I} {p q : R.D} {i j : R.I}


open Ground Ground.Rules
variable {m : Tests R} {c : Bin R.I} {x y : R.Point} {h : Good R e}
namespace Pair

open Ground.Arrays
variable (s : Pair m p c) [WideColumns μ]

def nearTests (e : State R.D R.I) :=
  s.outTest (inParents s.outer) e ∧
    Receives (R:=R) s.startBits (fun _ => Tokens.simple (inParents s.outer))
      (fun t => liveAt s.left t.val) point e

def farTests (e : State R.D R.I) :=
  s.outTest (fun r i => inParents s.outer r i ∨ inOuter s.outer r i) e ∧
    Receives (R:=R) s.startBits
      (fun _ => Tokens.simple (fun r => Assemble.twoCopies (inOuter s.outer r)))
      (fun t => liveAt s.left t.val) twin e

theorem nearGraphs (h : Avoids s.a.dia s.left.domain s.outer.far s.a.bits)
    (u : s.a.bits.Dense (Witnessed s.left.domain s.outer.near)) :
    Possible s.nearTests := by
  have a := s.firstRules.toParents s.startBits s.left s.both.stable h
  obtain ⟨f,b⟩ := s.firstRules.fromParents s.startBits s.both.fixed (orbitBound s.q) u
  exact (s.getOut a).and (openInjection (R:=R) b point pointOld (fun g i => moveBadge g.val i))

theorem farGraphs (u : s.a.bits.Dense (Witnessed s.left.domain s.outer.far)) :
    Possible s.farTests := by
  have a := s.firstRules.toBoth s.startBits s.left s.both.stable
  obtain ⟨f,b⟩ := s.firstRules.fromOutside s.startBits s.both.fixed (orbitBound s.q) u
  exact (s.getOut a).and (openInjection (R:=R) b twin twinOld twinShift)

end Pair

end Frame
end Suborder
end Setup
end
end DiagramStage.Construction
