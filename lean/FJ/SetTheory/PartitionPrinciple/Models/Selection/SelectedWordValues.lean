import FJ.SetTheory.PartitionPrinciple.Models.Selection.SelectedMeaning

/-! Equality of actual values of retained words is precisely
equality in the local test at a retained common extension. -/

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

variable {L : Speech q} {r t : Above q} {a : R.P} {c : Bin R.I}

namespace Meaning
variable {v : WordIndex R} (b : Meaning m L e) (h : Good R e)

variable (d : Lexicon m e)
include b h d

theorem apart (k : here e t) (a : has e w) (c : has e v)
    (l : has e i) (u : Speech.apart L w v t i) :
    h.read.see (wordName m w) ≠ h.read.see (wordName m v) := by
  obtain ⟨o,n⟩ := b.different h k u
  have g : h.labAt i ∈ h.read.see (wordName m w) := (Tab.member h (d.word w a) l).mpr o
  intro eq
  rw [eq] at g
  exact n ((Tab.member h (d.word v c) l).mp g)

variable [Material.Sets (R.V e)]

theorem coincide (k : here e t) (a : has e w) (c : has e v)
    (o : L.same t w v) : h.read.see (wordName m w) = h.read.see (wordName m v) := by
  apply Material.Sets.ext
  intro z
  refine (Tab.entries h (d.word w a) z).trans (Iff.trans ?_ (Tab.entries h (d.word v c) z).symm)
  exact exists_congr fun i => and_congr_right fun _ => and_congr (b.equivalent h k o i) Iff.rfl

theorem same (k : here e t) (a : has e w) (c : has e v)
    (l : L.named t w) (u : L.named t v) :
    L.same t w v ↔ h.read.see (wordName m w) = h.read.see (wordName m v) := by
  refine ⟨b.coincide h d k a c,fun z => Classical.byContradiction fun n => ?_⟩
  obtain ⟨r,g,i,j,o|o⟩ := b.heard.diff t k w v a c l u n
  · exact b.apart h d g a c j o z
  exact b.apart h d g c a j o z.symm

end Meaning

namespace Input
variable {h : Good R e} [Material.Sets (R.V e)] (d : Input h x y)
include d

theorem row (f : Lexicon (input x y) e) (u : has e i) :
    Material.classAt (h.read.see y) (h.labAt i)
      (h.read.see (wordName (input x y) (some i,[]))) := by
  intro z
  refine (Tab.entries h (f.word _ (f.index _ u)) z).trans ?_
  constructor
  · rintro ⟨j,k,t,rfl⟩
    exact (d.relation u k).mp t
  intro g
  obtain ⟨j,k,_,rfl⟩ := (h.inSide d.family.toSides _ _).mp (d.sub _ (d.part.atDomain g).2)
  exact ⟨j,k,(d.relation u k).mpr g,rfl⟩

end Input
end Frame
end Suborder
end Setup
end
end DiagramStage.Construction
open DiagramStage.Construction.Setup.Suborder.Frame
#print axioms Meaning.same
#print axioms Input.row
