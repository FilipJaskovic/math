import FJ.SetTheory.PartitionPrinciple.Models.Selection.SelectedLanding

/-! Translation of the two local tests for equivalence classes.
Supply a real row for every named token. Distinguish unequal
tokens by one active label, not just a label in the ground list. -/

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


abbrev Speech (q : R.Pos) := LocalClasses.Language (Above q) R.I (WordIndex R)
variable {r s : Above q} {v : WordIndex R}

namespace Speech
def apart (L : Speech q) (w v : WordIndex R) (s : Above q) (i : R.I) :=
  L.read s w i ∧ ∀ t, s ≤ t → ¬L.read t v i

structure Listened (L : Speech q) (e : State R.Pos R.I) : Prop where
  row : ∀ r, here e r → ∀ w, has e w → L.named r w →
    ∃ s, here e s ∧ ∃ i, has e i ∧ L.domain s i ∧ L.same s w (L.row i)
  diff : ∀ r, here e r → ∀ w v, has e w → has e v →
    L.named r w → L.named r v → ¬L.same r w v →
    ∃ s, here e s ∧ ∃ i, has e i ∧ (apart L w v s i ∨ apart L v w s i)

theorem listen [Narrow μ] [SmallFrame R] (L : Sheet R.I → Speech q) :
    Possible (fun e : State R.Pos R.I => Listened (L e.F) e) := by
  letI := Narrow.closed (μ:=μ)
  have a := Possible.each fun r : Above q =>
    Possible.each fun w : WordIndex R =>
      (land r fun F s i => (L F).domain s i ∧ (L F).same s w ((L F).row i)).and
      (Possible.each fun v => land r fun F s i => apart (L F) w v s i ∨ apart (L F) v w s i)
  apply ((aboveTest q).and a).map
  rintro e ⟨b,g⟩
  constructor
  · intro r d w f h
    exact (g r ((b r).mpr d.1) w f).1 d.2
      (fun _ k => (L e.F).appear ((L e.F).up k h))
  intro r d w v j k x y l
  apply (g r ((b r).mpr d.1) w j).2 v k d.2
  intro t c
  obtain ⟨s,p,⟨i,f⟩|⟨i,f⟩⟩ := (((L e.F).decide x y).resolve_left l).2 t c
  · exact ⟨s,p,i,.inl f⟩
  exact ⟨s,p,i,.inr f⟩

def empty (q : R.Pos) : Speech q where
  named _ _ := False
  same _ _ _ := False
  read _ _ _ := False
  domain _ _ := False
  row _ := (none,[])
  up _ u := u
  later _ u := u
  canonical u := u
  appear u := u.elim
  equal u := u.elim
  decide u := u.elim

end Speech
end Frame
end Suborder
end Setup
end
end DiagramStage.Construction
open DiagramStage.Construction.Setup.Suborder.Frame
#print axioms Speech.listen
