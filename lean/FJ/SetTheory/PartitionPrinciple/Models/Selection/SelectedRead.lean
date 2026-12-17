import FJ.SetTheory.PartitionPrinciple.Models.Selection.SelectedLists

/-! An active label belongs to the interpreted table exactly when
the marked filter meets its Boolean value. Retain a condition of
the filter witnessing this assertion for each active label. -/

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

variable {m : Tests R} {z : Tab R} {x y : R.Point} {w : WordIndex R}

namespace Tab

structure Present (z : Tab R) (e : State R.Pos R.I) : Prop where
  used : Used R.names e (name z)
  cut : restricts e (written z)
  both : combo e R.P R.I
  condition : ∀ i, has e i → Basis.reads (R.run.filter e) (z i) →
    ∃ m, has e m ∧ (R.run.filter e).seen m ∧ (z i).holds m

theorem prepare (u : R.names.old (name z)) : Possible (Present z) := by
  have a := Possible.each fun i => R.run.retain (A:=(z i).holds) (fun _ _ h b => Value.stronger _ h b)
  apply ((Possible.haveAt₁ (name z)).and ((restrictTest (written z)).and
    ((Event.Stage.combine R.P R.I).and a))).map
  exact fun _ ⟨w,c,b,k⟩ => ⟨⟨u,w⟩,c,b,k⟩

theorem entries (h : Good R e) (a : Present z e) (v : R.V e) :
    v ∈ h.read.see (name z) ↔
      ∃ i, has e i ∧ Basis.reads (R.run.filter e) (z i) ∧ v = h.labAt i := by
  refine (h.read.part a.cut a.used v).trans ?_
  constructor
  · rintro ⟨⟨m,i⟩,l,k,t,b⟩
    exact ⟨i,((a.both m i).mp l).2,⟨m,t,k⟩,b⟩
  rintro ⟨i,u,b,rfl⟩
  obtain ⟨m,v,t,k⟩ := a.condition _ u b
  exact ⟨(m,i),(a.both _ _).mpr ⟨v,u⟩,k,t,rfl⟩

theorem member (h : Good R e) (a : Present z e) (u : has e i) :
    h.labAt i ∈ h.read.see (name z) ↔ Basis.reads (R.run.filter e) (z i) := by
  refine (entries h a _).trans ?_
  constructor
  · rintro ⟨j,l,k,b⟩
    cases h.distinct u l b
    exact k
  exact fun k => ⟨i,u,k,rfl⟩

end Tab

def wordName (m : Tests R) (w : WordIndex R) := Tab.name (decode m w)

structure Lexicon (m : Tests R) (e : State R.Pos R.I) : Prop where
  word : ∀ w, has e w → Tab.Present (decode m w) e
  index : ∀ i : R.I, has e i → has e ((some i,[]) : WordIndex R)

theorem lexicon (p : pinned m) : Possible (Lexicon m) := by
  apply ((Possible.each fun w => Tab.prepare (everyWord p w)).and
    (Possible.each fun i : R.I => Possible.haveAt ((some i,[]) : WordIndex R))).map
  exact fun _ l => ⟨l.1,l.2⟩

end Frame
end Suborder
end Setup
end
end DiagramStage.Construction
open DiagramStage.Construction.Setup.Suborder.Frame
#print axioms lexicon
#print axioms Tab.entries
