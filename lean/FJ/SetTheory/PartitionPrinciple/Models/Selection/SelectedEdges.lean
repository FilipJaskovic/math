import FJ.SetTheory.PartitionPrinciple.Models.Selection.SelectedBatches

/-! A concrete relation on the chosen parent and child labels.
Each full tile covers its entire range in this relation. -/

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

open Material.Evidence

def roster (R : Frame S) : Roster R.D R.Id where
  edge := Edge
  later h e := Tile.Edge.later e h
  single u v := eqI (Tile.Edge.single u v)
  types := by
    intro p i j u
    change p.val.Edge (R.forget i) (R.forget j) at u
    have x := u.child
    have y := u.parent
    exact ⟨x,y⟩

variable {p : R.D} {i j : R.I}
theorem active (z : Full p) (u : R.sites.has p i) : R.roster.covers i p := by
  rcases ParentGraph.active (S:=S) (p:=p.val) (i:=R.forget i) z u with ⟨j,h⟩ | ⟨j,h⟩
  · exact .inl ⟨R.lift j (inside p (Tile.Edge.target h)),h⟩
  exact .inr ⟨R.lift j (inside p (Tile.Edge.source h)),h⟩

theorem moveEdge (g : R.G) (e : Edge p i j) : Edge (g • p) (g • i) (g • j) :=
  Tile.moveEdge g.val e

variable [Capacity M]
open Ground ProductName

theorem freshParent (hq : Full q) :
    ∃ r : R.D, q ≤ r ∧ Full r ∧ ∃ j : R.I,
      j.1 = true ∧ R.ground.has r j ∧ ¬ R.ground.has q j := by
  obtain ⟨r,u,b⟩ := next hq
  obtain ⟨i,j,e,l⟩ := Tile.freshEdge (p:=q.val) (t:=r.val) u b S.D.A.proper
  exact ⟨r,Tile.Along.below u,b,R.lift j (inside r e.target),e.parent,e.target,l⟩

theorem covers (R : Frame S) (i : R.I) : CountableGround.reaches (· ≤ ·) (R.roster.covers i) := by
  intro t
  obtain ⟨s,h,u,_,b⟩ := R.wide t (emptyBits R.I M) (some i)
  exact ⟨s,h,active u (b i rfl)⟩

def enlarge (a : Marked R.ground κ) (t : R.D) (h : a.dia ≤ t) : Marked R.ground κ :=
  ⟨t,a.bit,a.clear,fun x => R.ground.mono h (a.covered x),a.thin⟩

theorem enlargeLe {a : Marked R.ground κ} {t : R.D} (h : a.dia ≤ t) :
    a ≤ enlarge a t h := ⟨h,id⟩

theorem start [FitsRows M κ] (p r : R.D) (c : Bits R.I κ) (z : Option R.I) :
    ∃ m : Marked R.ground κ, p ≤ m.dia ∧ m.bits = c ∧ Full m.dia ∧
      (∀ i, R.ground.has r i → R.ground.has m.dia i) ∧
      ∀ i, z = some i → R.ground.has m.dia i := by
  obtain ⟨s,a,_,u,v⟩ := R.wide p c z
  obtain ⟨t,k,l,w⟩ := joint s r
  exact ⟨⟨t,c.bit,c.clear,fun e => R.ground.mono k (u _ _ _ e),c.thin⟩,
    Order.trans a k,rfl,l,w,fun _ h => R.ground.mono k (v _ h)⟩

end Frame
end Suborder
end Setup
end
end DiagramStage.Construction
