import FJ.SetTheory.PartitionPrinciple.Models.Consequences.Enclosure
import FJ.SetTheory.PartitionPrinciple.Forcing.Queries.RankQuery

/-! An internal relation reading support identifiers. Retain a certificate
and its digit together, with both endpoints prescribed. -/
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



open Ground.RowRank
namespace Row
abbrev Entry (R : Frame S) := Address μ R.I

def keyName (w : Entry R) : R.Point :=
  Tree.pair none (point (w.data PUnit.unit)) (digit w.tag)

theorem keyOld (w : Entry R) : R.names.old (keyName w) :=
  HS_pair _ (pointOld _) (HS_constant _ _)

theorem keyShift (g : H q) (w : Entry R) :
    move g.val (keyName w) ≈ₜ keyName (g • w) := by
  unfold keyName
  rw [move_pair]
  exact pair_match (moveBadge _ _) (move_constant _ _)

structure Keys (R : Frame S) (e : State R.D R.I) : Prop where
  nums : ListTest R.C μ e
  make : ∀ i : R.I, has e i → ∀ m : μ, has e m → has e (atIndex i m)
  read : ∀ w : Entry R, has e w → has e (w.data PUnit.unit) ∧ has e w.tag

theorem keys (R : Frame S) : Possible (Keys R) := by
  have k := Possible.each (D:=R.D) (I:=R.I) fun i : R.I =>
    Possible.each fun m : μ => Possible.haveAt (atIndex i m)
  have l := Possible.each (D:=R.D) (I:=R.I) fun w : Entry R =>
    (Possible.haveAt (w.data PUnit.unit)).and (Possible.haveAt w.tag)
  apply ((listTest R.C μ).and (k.and l)).map
  exact fun _ ⟨t,a,b⟩ => ⟨t,a,b⟩

theorem Keys.name (t : Keys R e) (h : Good R e) {w : Entry R} (u : has e w) :
    h.read.see (keyName w) =
      Material.Language.pair (h.labAt (w.data PUnit.unit)) (h.read.num w.tag) :=
  h.read.two (h.pointUsed (t.read _ u).1) (h.read.tag t.nums.toDigits (t.read _ u).2)

variable {A : DiagramForcing.Basis (H q) R.I ArraySize.K}

def Accepts (T : Lines (R:=R) q A.Below (Entry R)) (e : State R.D R.I) (r : Above q)
    (w : Entry R) (j : R.I) := ∃ d, d.val.Read e.F ∧ T d r w j

def Lookup (T : Lines (R:=R) q A.Below (Entry R)) (e : State R.D R.I) :=
  ∀ r : Above q, here (R:=R) e r → ∀ i : R.I, has e i → ∀ j : R.I, has e j →
    (∃ m : μ, Accepts T e r (atIndex i m) j) →
    ∃ (m : μ) (d : A.Below), has e m ∧ has e d ∧ d.val.Read e.F ∧ T d r (atIndex i m) j

theorem lookup (T : Lines (R:=R) q A.Below (Entry R)) : Possible (Lookup T) := by
  have k := Possible.each (D:=R.D) (I:=R.I) fun r : Above q =>
    Possible.each fun i : R.I => Possible.each fun j : R.I =>
      Possible.clause (fun z : μ × A.Below => z.2.val)
        (fun z => T z.2 r (atIndex i z.1) j)
  apply (k.and ((aboveTest (R:=R) q).and (Event.Stage.combine μ A.Below))).map
  rintro e ⟨a,b,c⟩ r d i g j l ⟨m,f,x,y⟩
  obtain ⟨⟨n,v⟩,s,t,u⟩ := a r ((b _).mpr d.1) i g j l ⟨(m,f),x,y⟩
  exact ⟨n,v,((c _ _).mp s).1,((c _ _).mp s).2,t,u⟩

end Row

end Frame
end Suborder
end Setup
end
end DiagramStage.Construction
