import FJ.SetTheory.PartitionPrinciple.Models.Selection.SelectedVertices

/-! Acting above one diagram and on its components. -/

namespace DiagramStage.Construction
open LiftedProbe (Order)
open HorizontalProbe (Monoid)
open DiagramStage.System (source endpt root)
open DiagramForcing DiagramSelection LocalClasses
open Ground (Above)
noncomputable section

variable {M N κ : Type 1} [Index M]

open CountableGround.Closure
namespace Setup
variable {S : Setup M N}
namespace Suborder

namespace Frame
variable {R : Frame S}

variable {q : R.D} {r s : Above q} {v w : Vertex (Above q)}

abbrev H (q : R.D) := (fixed R.sites R.G q).Elem

def big (g : H q) : S.group q.val := ⟨g.val.val,fixedAt.mp g.ok⟩

theorem fixedD (g : H q) : g.val • q = q := eqD (clubFix (big g))

instance : Action (H q) (Above q) where
  smul g r := ⟨g.val • r.val, by simpa only [fixedD] using OrderedAction.mono g.val r.over⟩
  ident r := Above.ext (Action.ident (G:=R.G) r.val)
  compose a b r := Above.ext (Action.compose a.val b.val r.val)

instance : OrderedAction (H q) (Above q) where
  mono g r t h := OrderedAction.mono g.val (show r.val ≤ t.val from h)

theorem upAt (g : H q) (r : Above q) : up (g • r) = big g • up r := rfl

theorem extendAt (g : H q) (v : Vertex (Above q)) :
    extend (g • v) = big g • extend v := by
  apply Vertex.ext
  · rfl
  intro x
  constructor
  · rintro ⟨s,a,rfl⟩
    change (extend v).has (up (Inv.inv g • s))
    exact ⟨_,a,rfl⟩
  intro a
  change (extend v).has (Inv.inv (big g) • x) at a
  obtain ⟨s,b,e⟩ := a
  refine ⟨g • s,(Vertex.here g).mpr b,?_⟩
  rw [upAt,e,undoAct]

def bigLoop (g : (v.stab (H q)).Elem) : ((extend v).stab (S.group q.val)).Elem :=
  ⟨big g.val,by
    change (extend v).Link (big g.val • extend v)
    rw [← extendAt]
    exact linkUp g.ok⟩

theorem sizeH [SmallFrame R] (q : R.D) : Size M (H q) :=
  R.sizeG.via PartGroup.Elem.val (fun _ _ h => PartGroup.Elem.ext h)

variable [Capacity M]

def fixing (q : R.D) : Ground.Fixing R.ground q (H q) where
  perm := PartGroup.Elem.val
  fix := fun a => a.ok
  acts _ _ := rfl
  index _ _ := rfl

omit [Capacity M] in
def sitesAt (q : R.D) : Sites (Above q) R.I where
  has r := R.sites.has r.val
  mono := fun h _ => R.sites.mono h

theorem rigid (g : H q) (r : Above q) (u : (sitesAt q).Fix r g) :
    g • r = r := Above.ext (R.ground.rigidity g.val r.val u)

end Frame
end Suborder
end Setup
end
end DiagramStage.Construction
