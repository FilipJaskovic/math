import FJ.SetTheory.PartitionPrinciple.Models.Consequences.ThreeTypes
import FJ.SetTheory.PartitionPrinciple.Forcing.Queries.BothPowers

/-! The two sorts together, up to the omitted part of the child set,
have enough positions to code pairs. Transfer the resulting injection
back to the child set. -/
namespace DiagramStage.Construction
open LiftedProbe (Order)
open HorizontalProbe (Monoid)
open DiagramStage.System (source endpt root)
open DiagramForcing DiagramSelection LocalClasses
open Ground (Above)
noncomputable section

variable [ArraySize] {μ N : Type 1} [DiagramStage.Index μ] [Columns μ]

open CountableGround.Closure
namespace Setup
variable {S : Setup μ N}
namespace Suborder

namespace Frame
variable {R : Frame S}


open CountableGround Event SymmetricTree Tree Name Event.Stage
open ProductName SymmetricTree.Stock
variable {e : State R.D R.I} {p q : R.D} {i j : R.I}



open Material.Cardinals
variable {c : Bin R.I} {x y : R.Point} {h : Good R e}

theorem canonicalPartition (R : Frame S) : Possible (fun e => ∀ h : Good R e, Family R e →
    ∀ [Material.Sets (R.V e)], Material.BadPartition (h.sort false) (h.sort true)) := by
  apply (R.fibres.and ((Conflict.trials R).and (R.square.and R.inhabited))).map
  rintro e ⟨w,t,u,v⟩ h f _
  exact Material.badPartition (h.projection f) (w h f)
    (Conflict.excludes h f t) (u h f) (v h f)

namespace Pair
variable (s : Pair (input x y) p c)

def space [Base (R.V e)] (h : Good R e) := join (h.sort true) (h.read.see s.outsideName)

theorem labels [Base (R.V e)] (f : Family R e) (l : s.Outside e)
    (u : (Event.down e.d).seen s.q) :
    Decodes h (Tokens.simple (Ground.Arrays.combined s.outer)) point
      (Material.el (s.space h)) := by
  have g : Material.el (s.space h) =
      Material.both (h.sort true) (h.read.see s.outsideName) :=
    funext fun _ => propext mem_join
  rw [g]
  exact h.join (h.parents f u) (l.labels h)

theorem sameSpace :
    Possible (fun e => (Event.down e.d).seen s.q →
      ∀ h : Good R e, Family R e → ∀ [Material.Sets (R.V e)] [Base (R.V e)],
        h.sort false ≈ₛ s.space h) := by
  apply ((s.prepareOutside.and (Bounded.prepare (R:=R) s.q)).and
    (R.seed.and (R.fibres.and R.canonicalPartition))).map
  rintro e ⟨⟨l,a⟩,d,w,b⟩ u h f _ _
  exact combinedSame (d h f).choiceWO (h.projection f) (w h f) (b h f)
    (l.sub h f) (h.apart f) (s.omitted f l a u)

theorem queryBound [ClosedRows ArraySize.K] [SmallFrame R] {K E : Type 1} (pack : K → (E → μ) → μ)
    (k : Size μ K) (n : Size Nat E) :
    DiagramForcing.Small μ (s.firstRules.bothTests s.left pack) :=
  s.firstRules.bothBound s.left pack
    (budget binaryCuts s.outer (m:=input x y) (fun _ t => s.base _ (t.under s.le₁))) k n

theorem combine :
    Possible (fun e => (R.run.filter e).seen s.endMark →
      ∀ h : Good R e, Family R e → ∀ [Material.Sets (R.V e)] [Base (R.V e)],
        h.sort false ⊗ h.sort false ≼ h.sort false) := by
  let A := s.outer.basis (a:=s.a) rfl
  have a := openInjection (s.firstRules.validBoth A (two μ) two_inj)
    coupled coupledOld coupledShift
  apply ((a.and R.duos).and (s.prepareOutside.and s.sameSpace)).map
  rintro e ⟨⟨l,n⟩,o,t⟩ ⟨v,r,b,z⟩ h f _ _
  have u : (Event.down e.d).seen s.q := ⟨r,b,Order.trans s.over z⟩
  have j := t u h f
  have d := s.labels (h:=h) f o u
  obtain ⟨_,m⟩ := l h ⟨e.F,1,v⟩ rfl _ _ (n.pairs h d Ground.Arrays.combined_mono) d
  exact (j.prod j).fwd.trans (m.cleaned.trans j.bwd)

end Pair

theorem childSquare (R : Frame S) : Possible (fun e =>
    ∀ h : Good R e, Family R e → ∀ [Material.Sets (R.V e)] [Base (R.V e)],
      h.sort false ⊗ h.sort false ≼ h.sort false) := by
  obtain ⟨j,_⟩ := R.inhabits
  let x : R.Point := point j
  have u : R.names.old x := pointOld _
  let s (m : R.P) := Classical.choice (Pair.existsAt (Columns.length (μ:=μ))
    (inputPinned u u) (inputChild x x) m.dia m.bits)
  have l (m : R.P) : m ≤ (s m).endMark :=
    ⟨Order.trans (s m).oldD (Order.trans (s m).le₁ (s m).over),fun t => (s m).oldK _ _ _ t⟩
  exact (hitImage (fun m => (s m).endMark) l).under fun m => (s m).combine

theorem cardinalBasis (R : Frame S) [Regime R] : Possible (fun e => ∀ h : Good R e, Family R e →
    ∀ [Material.Sets (R.V e)] [Material.Pairing (R.V e)] [Base (R.V e)],
      Basis (h.sort false) (h.sort true)) := by
  apply (R.seed.and (R.reversal.and (R.canonicalPartition.and
    (R.childSquare.and R.threeTypes)))).map
  rintro e ⟨d,r,b,g,t⟩ h f _ _ _
  exact ⟨d h f,r,b h f,g h f,t h f⟩

end Frame
end Suborder
end Setup
end
end DiagramStage.Construction
