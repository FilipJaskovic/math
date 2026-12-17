import FJ.SetTheory.PartitionPrinciple.Diagrams.Stages
import FJ.SetTheory.PartitionPrinciple.Diagrams.Readings
import FJ.SetTheory.PartitionPrinciple.Diagrams.Horizontal

/-!
Old tests and the horizontal boundary used by Readings.lean.
The order on old lifts at a new root is computed by comparing at
an old stage. The two remaining one-letter inputs are stability of
single symbols and reflection of successful tests before the boundary.
-/
namespace ProbeOrigin
open LiftedProbe ProbeTests ProbeReadings Data
open Order (trans)
open OldStages (OldSystem divAt)

section OrderTest
variable {P O H : Type 1} [Horizontal H] [Data P H] [Data O H]

/-- O is the original system. A representative a from O has image p
if p is its restriction, possibly to a new root. -/
structure Presentation (O P H : Type 1) [Horizontal H] [Data O H] [Data P H] where
  rep : O → P → Prop
  endpoint : ∀ {a p}, rep a p → hor p = hor a
  zero : ∀ {a p}, rep a p → size p = 0
  cover : ∀ {p}, size p = 0 → ∃ a, rep a p
  extend : ∀ {a : O} {d : H}, act a ≤ d → ∃ p, rep a p ∧ act p = d
  orderTest : ∀ {a b p q}, rep a p → rep b q →
    (p ≤ q ↔ act p ≤ act q ∧ divAt (act q) a b)

variable [OldSystem O H] (A : Presentation O P H) {f g r : P}
include A

theorem oldIntersection (eq : act f = act g) (sf : size f = 0) (sg : size g = 0)
    (sr : size r = 0) (fr : f ≤ r) (gr : g ≤ r) : ∃ j, OldResult f g j := by
  obtain ⟨a,pa⟩ := A.cover sf
  obtain ⟨b,pb⟩ := A.cover sg
  obtain ⟨c,pc⟩ := A.cover sr
  have h := (A.orderTest pa pc).mp fr
  have k := (A.orderTest pb pc).mp gr
  obtain ⟨w,d,u⟩ := OldStages.solution h.1 h.2 k.2
  obtain ⟨j,pj,ej⟩ := A.extend u.root.right
  have jd := leOfEq ej.symm
  have z := trans u.root.left jd
  have tests := u.leastAt _ jd
  refine ⟨j,A.zero pj,(A.orderTest pa pj).mpr ⟨z,tests.1⟩,
    (A.orderTest pb pj).mpr ⟨trans (leOfEq eq.symm) z,tests.2.1⟩,?_,?_,?_⟩
  · intro y sy fy gy
    obtain ⟨v,pv⟩ := A.cover sy
    obtain ⟨ay,by'⟩ := (A.orderTest pa pv).mp fy
    have cy := ((A.orderTest pb pv).mp gy).2
    have ds := (u.whereSuccess _ ay).mp ⟨v,by',cy⟩
    exact (A.orderTest pj pv).mpr ⟨trans (leOfEq ej) ds,(u.leastAt _ ds).2.2 v by' cy⟩
  · rw [A.endpoint pa,A.endpoint pb,A.endpoint pj]
    exact u.endpoint
  · rw [ej]
    exact fun h _ => u.oldRoot h

end OrderTest

open HorizontalProbe
local instance mode (H : Type 1) [Monoid H] [Step H] : Horizontal H := horizontal H

variable {H P O : Type 1} [Monoid H] [Step H] [Data P H] [Data O H]

def edge (x : H) := x * Step.b

/-- Reflection concerns only the region in which the alphabet is
unchanged. It requires no conclusions about roots past the boundary. -/
structure Symbols (P H : Type 1) [Monoid H] [Step H] [Data P H] : Prop where
  single : ∀ {p : P}, letter p → Front p p
  project : ∀ {p : P}, letter p → Step.symbol (hor p)
  still : ∀ {p q : P} {d : H}, letter p → Restricts p q d → letter q
  before : ∀ {p q q' : P} {d : H}, Simple p q → act p = act q →
    Restricts q q' d → ¬edge (hor q) ≤ d → p ≤ q' → p ≤ q

open Algebra
variable [Algebra P H] (letters : Symbols P H)
include letters

theorem boundary {p g t : P} {x : H} (k : letter p) (f : Front g t) (n : ¬hor t ≤ hor p)
    (px : hor p ≤ x) (gx : hor g ≤ x) : edge (hor p) ≤ x := by
  rcases f with ⟨z,rfl⟩ | ⟨_,s⟩
  · exact boundaryOld (letters.project k) (zeroHor z) n px gx
  exact boundaryLetter (letters.project k) (letters.project s.kind) n px (trans (horiz s.le) gx)

variable [OldSystem O H] (A : Presentation O P H)
include A

theorem facts : Facts P H edge where
  oldJoin := oldIntersection A
  past lp op := atOld (letters.project lp) op (Algebra.range _)
  across lp fg eq n := boundary letters lp fg n (Algebra.range _)
    (trans (Algebra.range _) (leOfEq eq.symm))
  still := letters.still
  prior := letters.before

variable {crossing : P → P → Prop} (records : RootData P H edge crossing)
include records

theorem rules : Rules P H := by
  letI := facts letters A
  exact ProbeTests.rules (tests (Readings.mk records (boundary letters)))

theorem joins {f g : P} (co : Compatible f g) : ∃ j, Result f g j := by
  letI := rules letters A records
  exact continuation co

/-- A restriction of the marker at the successful joint root
is a continuation of the proposed divisor, even if the original
common continuation passes several additional cuts. -/
theorem atMarker {a m k g v : P} {path : Nat → P}
    (c : Trace (hor a) (hor m) (act k) (fun n => act (path n)))
    (full : act a = hor a) (marker : act m = hor m)
    (before : ∀ n, act (path n) ≤ hor m) (ga : g ≤ a) (gv : g ≤ v) (mv : m ≤ v)
    (last : act v ≤ act k) (early : act v ≠ act k) :
    ∃ w, Restricts m w (act v) ∧ g ≤ w := by
  have ht := trans (active ga) (leOfEq full)
  have hm := trans (leOfEq marker.symm) (active mv)
  obtain ⟨i,hi⟩ := c.early ht (active gv) hm (fun h => early (Order.antisymm last h))
  have e := trans (Algebra.range g) (trans hi (before i))
  obtain ⟨j,r⟩ := joins letters A records ⟨v,gv,mv⟩
  obtain ⟨w,mw⟩ := restrictTo (active mv)
  have jw := vertical r.diagram.right mw.below (r.horizontal.lowerOfLe e)
    (trans (active (r.diagram.least gv mv)) (leOfEq mw.root.symm))
  exact ⟨w,mw,trans r.diagram.left jw⟩

/-- At insertion it suffices to reflect old prefixes of the one
open marker into the old system. At later stages this is the old
comparison with the restricted marker. -/
theorem omitted {a m k f : P} {path : Nat → P}
    (c : Trace (hor a) (hor m) (act k) (fun n => act (path n)))
    (full : act a = hor a) (marker : act m = hor m)
    (before : ∀ n, act (path n) ≤ hor m)
    (inside : ∀ n, path n ≤ a) (ranks : ∀ n, Step.prior (act (path n)))
    (sa : size a = 0) (sm : size m = 0 ∨ letter m)
    (test : ∀ {g w d}, g ≤ a → Step.prior (act g) → size g = 0 →
      Restricts m w d → g ≤ w → d ≤ act k → d ≠ act k → ∃ i, g ≤ path i)
    (ak : a ≤ k) (mk : m ≤ k) (fa : f ≤ a) (outside : ∀ i, ¬f ≤ path i) :
    ∃ j, Result f m j ∧ act j = act k := by
  letI := rules letters A records
  refine exactProfile (path := path) ⟨sa,full,marker,inside,before,ranks,?_,?_,?_⟩
    ak mk fa outside
  · intro x d xh xd md dk n
    exact c.early xh xd md (fun k => n (Order.antisymm dk k))
  · intro v d mv _ _
    rcases sm with o | lm
    · exact Or.inl (Nat.eq_zero_of_le_zero (o ▸ mv.bound))
    have l := letters.still lm mv
    exact Or.inr ⟨v,letters.single l,mv.same.symm ▸ c.apart⟩
  · intro g v ga og sg gv mv dk n
    obtain ⟨w,mw,gw⟩ := atMarker letters A records c full marker before ga gv mv dk n
    exact test ga og sg mw gw dk n

end ProbeOrigin

#print axioms ProbeOrigin.oldIntersection
#print axioms ProbeOrigin.joins
#print axioms ProbeOrigin.omitted
