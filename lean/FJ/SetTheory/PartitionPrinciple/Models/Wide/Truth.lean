import FJ.SetTheory.PartitionPrinciple.Models.Wide.Retain
import FJ.SetTheory.PartitionPrinciple.Models.Selection.SelectedWordValues

/-! Material equality and equality of the two ground tables agree at
every retained common support. One marked test and, for a negative
decision, one retained separating label suffice. -/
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


namespace Tab
variable {U V : Tab R}

def separated (U V : Tab R) (e : State R.D R.I) :=
  ∃ i, has e i ∧ Basis.reads (R.run.filter e) (U i) ∧ ¬Basis.reads (R.run.filter e) (V i)

def decision (U V : Tab R) (e : State R.D R.I) :=
  Basis.reads (R.run.filter e) (equals U V) ∨ separated U V e ∨ separated V U e

theorem tell (U V : Tab R) : Possible (decision U V) := by
  have l (X Y : Tab R) (a : R.P) : Possible (fun e : State R.D R.I =>
      Difference X Y a → (R.run.filter e).seen a → separated X Y e) := by
    apply Possible.given
    intro d
    obtain ⟨i,t,h⟩ := d
    apply (Possible.haveAt i).map
    intro e b c
    refine ⟨i,b,⟨a,c,t⟩,?_⟩
    rintro ⟨v,k,y⟩
    obtain ⟨u,_,m,n⟩ := (R.run.filter e).common _ _ c k
    exact h _ m ((Y i).stronger n y)
  have a := R.run.meet (Decided U V) (fun p => decidedDense U V p p Order.rfl)
  apply (a.and (Possible.each fun m => (l U V m).and (l V U m))).map
  rintro e ⟨⟨m,b,v,t|t|t⟩,h⟩
  · exact .inl ⟨m,v,t⟩
  · exact .inr (.inl ((h m b).1 t v))
  exact .inr (.inr ((h m b).2 t v))

theorem iffReads (t : Basis.reads (R.run.filter e) (equals U V)) (i : R.I) :
    Basis.reads (R.run.filter e) (U i) ↔ Basis.reads (R.run.filter e) (V i) := by
  obtain ⟨m,g,a⟩ := t
  change Equates m U V at a
  constructor
  · rintro ⟨p,y,j⟩
    obtain ⟨n,z,k,l⟩ := (R.run.filter e).common _ _ g y
    exact ⟨n,z,(a n k i).mp ((U i).stronger l j)⟩
  rintro ⟨p,y,j⟩
  obtain ⟨n,z,k,l⟩ := (R.run.filter e).common _ _ g y
  exact ⟨n,z,(a n k i).mpr ((V i).stronger l j)⟩

theorem truth (h : Good R e) [Material.Sets (R.V e)]
    (d : decision U V e) (a : Present U e) (b : Present V e)
    {r : Above q} (p : here (R:=R) e r) (t : Ground.Supports r.val U)
    (u : Ground.Supports r.val V) :
    Ground.Same e.F r.val U V ↔ h.read.see (name U) = h.read.see (name V) := by
  constructor
  · rintro ⟨m,v,l,w⟩
    have g : (R.run.filter e).seen m := ⟨l,show (Event.down e.d).seen m.dia by rw [v]; exact p.2⟩
    apply Material.Sets.ext
    intro z
    refine (entries h a _).trans (Iff.trans ?_ (entries h b _).symm)
    exact exists_congr fun i => and_congr_right fun _ =>
      and_congr (iffReads (R:=R) (U:=U) (V:=V) (e:=e) ⟨m,g,w⟩ i) Iff.rfl
  intro l
  rcases d with ⟨m,v,w⟩|⟨i,k,y,z⟩|⟨i,k,y,z⟩
  · obtain ⟨d,_,s,j⟩ := (Event.down e.d).common _ _ p.2 v.2
    have e' : Ground.Same e.F m.dia U V := ⟨m,rfl,v.1,w⟩
    exact (e'.up j).down s t u
  · have k' := (member h a k).mpr y
    rw [l] at k'
    exact (z ((member h b k).mp k')).elim
  have k' := (member h b k).mpr y
  rw [← l] at k'
  exact (z ((member h a k).mp k')).elim

end Tab

end Frame
end Suborder
end Setup
end
end DiagramStage.Construction
