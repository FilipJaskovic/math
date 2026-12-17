import FJ.SetTheory.PartitionPrinciple.Models.Selection.SelectedInput

/-! The set name for a table is the list of all its true
label and condition pairs. Every table obtained by a finite word
from the input has a support, even before the binary stage. -/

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
variable {spec : Stage μ → Prop} {S : Setup μ N spec}
namespace Suborder

namespace Frame
variable [Presentation S] {R : Frame S}


open CountableGround Event SymmetricTree Tree Name Event.Stage
open ProductName SymmetricTree.Stock
variable {e : State R.Pos R.I} {p q : R.Pos} {i j : R.I}


abbrev WordIndex (R : Frame S) := R.Code ArraySize.K
abbrev Tab (R : Frame S) := Table R.board ArraySize.K
variable {m : Tests R}

namespace Tab
def written (z : Tab R) (u : R.P × R.I) := (z u.2).holds u.1
def name (z : Tab R) : R.Point :=
  portion (written z) (fun u => some (ProductName.mark u.1)) (fun u => point u.2)

omit [Columns μ] in
theorem shift (g : R.G) (z : Tab R) : move g (name z) ≈ₜ name (send g z) := by
  apply matching.mpr
  constructor
  · rintro ⟨⟨m,i⟩,v⟩
    exact ⟨⟨(g • m,g • i),(sent g z m i).mpr v⟩,rfl,moveBadge _ _⟩
  rintro ⟨⟨m,i⟩,v⟩
  have a := moveBadge (D:=R.Pos) g (Inv.inv g • i)
  have b := sent g z (Inv.inv g • m) (Inv.inv g • i)
  rw [undoAct] at a
  rw [undoAct,undoAct] at b
  refine ⟨⟨(Inv.inv g • m,Inv.inv g • i),b.mp v⟩,?_,a⟩
  exact congrArg some (congrArg ProductName.mark (undoAct g m))

theorem old {z : Tab R} (u : Ground.Supports p z) : R.names.old (name z) := by
  constructor
  · refine ⟨[p],fun g k => ?_⟩
    have b := shift g z
    rwa [u g (k p (List.mem_singleton.mpr rfl))] at b
  exact fun _ => pointOld _

end Tab

theorem supportStep {z : Tab R} (u : ∃ p, Ground.Supports p z) (t : List (R.Op ArraySize.K)) :
    ∃ p, Ground.Supports p (t.foldl applyOp z) := by
  induction t generalizing z with
  | nil => exact u
  | cons a t ih =>
    apply ih
    rcases a with g|⟨m,n⟩
    · obtain ⟨p,u⟩ := u
      exact ⟨_,u.move g⟩
    exact ⟨m.dia,(Marked.space R.board ArraySize.K).mixSupported m n z⟩

theorem everyWord (s : pinned m) (w : WordIndex R) :
    R.names.old (Tab.name (decode m w)) := by
  obtain ⟨p,k⟩ := s
  have i : ∃ q, Ground.Supports q (w.1.elim m.X m.E) := by
    cases w.1 with
    | none => exact ⟨p,fun g u => Ground.Membership.move (k g u).1⟩
    | some i =>
      obtain ⟨r,v⟩ := carried i
      obtain ⟨q,t,_,c⟩ := Presentation.merge p r
      refine ⟨q,fun g u => ?_⟩
      have a := Ground.Membership.move ((k g (fun j v => u _ (R.board.mono t v))).2 i)
      rw [show g • i = i from u i (c _ v)] at a
      exact a
  obtain ⟨q,b⟩ := supportStep i w.2
  exact Tab.old b

end Frame
end Suborder
end Setup
end
end DiagramStage.Construction
open DiagramStage.Construction.Setup.Suborder.Frame
#print axioms everyWord
