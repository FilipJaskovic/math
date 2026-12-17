import FJ.SetTheory.PartitionPrinciple.Models.Wide.Truth
import FJ.SetTheory.PartitionPrinciple.Models.Wide.FromQuotient
import FJ.SetTheory.PartitionPrinciple.Models.Selection.SelectedFive

/-! The values of a partition's canonical rows exhaust the material
quotient. A simultaneous section of the partition is unnecessary. -/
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

def rowName (m : Tests R) (i : R.I) := wordName m (some i,[])

def RowTests (m : Tests R) (e : State R.D R.I) :=
  ∀ i j, has e i → has e j → Tab.decision (m.E i) (m.E j) e

theorem rowTests (m : Tests R) : Possible (RowTests m) := by
  apply (Possible.each fun i => Possible.each fun j => Tab.tell (m.E i) (m.E j)).map
  exact fun _ a i j u v => a i u j v

variable (s : Pair (input x y) p c)
  [Material.Sets (R.V e)] (d : Input h x y)
include d

theorem listed (v : (Event.down e.d).seen s.q) (u : has e i) :
    h.labAt i ∈ h.read.see x ↔ ∃ r, here (R:=R) e r ∧ liveAt s.left e.F r i := by
  refine (d.domain u).symm.trans ?_
  constructor
  · rintro ⟨a,t,z⟩
    obtain ⟨r,k,g⟩ := h.holds d.family u v
    obtain ⟨r',k',g'⟩ := h.above v t.2
    obtain ⟨b,j,o,w⟩ := h.common k k'
    refine ⟨b,j,R.board.mono o g,?_⟩
    exact Sees.up ⟨a,rfl,t.1,z⟩ (Order.trans g' w)
  rintro ⟨r,k,_,a,j,l,t⟩
  exact ⟨a,⟨l,show (Event.down e.d).seen a.dia by rw [j]; exact k.2⟩,t⟩

theorem elements (v : (Event.down e.d).seen s.q) :
    Decodes h (Tokens.simple (liveAt s.left e.F)) point (Material.el (h.read.see x)) := by
  apply h.simple
  intro z
  constructor
  · intro a
    obtain ⟨i,k,_,rfl⟩ := (h.inSide d.family.toSides _ _).mp (d.sub _ a)
    obtain ⟨r,l,w⟩ := (s.listed d v k).mp a
    exact ⟨r,i,l,k,w,rfl⟩
  rintro ⟨r,i,l,k,w,rfl⟩
  exact (s.listed d v k).mpr ⟨r,l,w⟩

theorem quotientRows (v : (Event.down e.d).seen s.q)
    (f : Lexicon (input x y) e) (g : RowTests (input x y) e) :
    Decodes h (atRows s.left e.F) (rowName (input x y))
      (Material.rows (h.read.see x) (h.read.see y)) where
  names z := by
    constructor
    · rintro ⟨u,a,b⟩
      obtain ⟨i,k,_,rfl⟩ := (h.inSide d.family.toSides _ _).mp (d.sub _ a)
      obtain ⟨r,l,w⟩ := (s.listed d v k).mp a
      exact ⟨r,i,l,k,w,Material.Sets.ext fun t => (b t).trans (d.row f k t).symm⟩
    rintro ⟨r,i,l,k,w,rfl⟩
    exact ⟨_,(s.listed d v k).mpr ⟨r,l,w⟩,d.row f k⟩
  same := by
    intro r u t i j _ _ b n m w z a l
    exact Tab.truth h (g i j n m) (f.word _ (f.index _ n)) (f.word _ (f.index _ m))
      b (Window.supported (R:=s.left) (r:=t) (R.board.mono a w.1))
        (Window.supported (R:=s.left) (r:=t) (R.board.mono l z.1))

end Pair

end Frame
end Suborder
end Setup
end
end DiagramStage.Construction
