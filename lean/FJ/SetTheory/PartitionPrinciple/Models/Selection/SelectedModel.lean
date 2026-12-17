import FJ.SetTheory.PartitionPrinciple.Models.CountableGround.StockLabels

/-! Interpret the stock on the restricted diagram system. The model
uses the very same binary array and diagram cone in each comparison. -/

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

abbrev C (R : Frame S) := Guard R.Pos R.I
abbrev P (R : Frame S) := Mark R.board
abbrev names (R : Frame S) := shelf R.board
abbrev run (R : Frame S) := markedStage (R.coverBits (κ:=ArraySize.K))
abbrev V (R : Frame S) (e : State R.Pos R.I) := R.run.Model R.names e
abbrev Point (R : Frame S) := Name R.C
abbrev point (i : R.I) : R.Point := badge R.Pos i

theorem carried (i : R.I) : ∃ p, R.board.has p i := by
  obtain ⟨t,_,_,_,l⟩ := R.coverBits (Classical.choice R.init)
    (emptyBits R.I ArraySize.K) (some i)
  exact ⟨t,l _ rfl⟩

theorem pointOld (i : R.I) : R.names.old (point i) :=
  badgeOld (Classical.choose_spec (carried i))

structure Good (R : Frame S) (e : State R.Pos R.I) : Prop where
  read : Reader R.run R.names e
  lab : Event.Labels e
  kept : ∀ r, e.d.seen r → has e r

theorem good (R : Frame S) : Possible (Good R) := by
  apply ((R.run.reader (S:=R.names) (fun _ => HS_constant _ _)).and
    (labelsTest.and Possible.keeps)).map
  exact fun _ ⟨a,b,c⟩ => ⟨a,b,c⟩

theorem zf (R : Frame S) :
    Possible (fun e => Material.ZF (R.V e) ∧ Nonempty (Material.Pairing (R.V e)) ∧
      Nonempty (Material.Sets (R.V e))) :=
  R.run.zf (Stock.adequate R.board ArraySize.K)

namespace Good
variable (h : Good R e)

def labAt (i : R.I) : R.V e := h.read.see (point i)

include h in
theorem pointUsed (t : has e i) : Used R.names e (point i) :=
  ⟨pointOld _,h.lab.stored _ t⟩

theorem bit (t : has e i) {k : ArraySize.K} (u : has e k) :
    h.read.num k ∈ h.labAt i ↔ e.F i k = true := by
  refine (h.read.entry (h.pointUsed t) _).trans ?_
  constructor
  · rintro ⟨⟨p,l⟩,g,⟨b,_⟩,s⟩
    have f : k = l := h.read.num_inj h.lab.marks u ((h.lab.combo p l).mp g).2 s
    rw [f]
    exact b _ _ _ ⟨rfl,rfl,rfl⟩
  intro b
  obtain ⟨p,y,m⟩ := h.lab.live
  refine ⟨(p,k),(h.lab.combo p k).mpr ⟨y,u⟩,⟨?_,Event.old m⟩,rfl⟩
  rintro _ _ _ ⟨rfl,rfl,rfl⟩
  exact b

theorem distinct (t : has e i) (u : has e j) (l : h.labAt i = h.labAt j) : i = j := by
  apply Classical.byContradiction
  intro no
  obtain ⟨k,d,x,y⟩ := h.lab.cuts i j t u no
  have m := (h.bit t d).mpr x
  rw [l,h.bit u d,y] at m
  contradiction

end Good
end Frame
end Suborder
end Setup
end
end DiagramStage.Construction
#print axioms DiagramStage.Construction.Setup.Suborder.Frame.zf
#print axioms DiagramStage.Construction.Setup.Suborder.Frame.Good.distinct
