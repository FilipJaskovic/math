import FJ.SetTheory.PartitionPrinciple.Models.Selection.SelectedConflict

/-! The active tuple witnesses of a collision or a missing value
are enough to refute each graph proposed inside the model. -/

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

namespace Conflict
variable {x : R.Point} {m n : R.P} {t : Option DiagramForcing.Two → R.I}


def ready (e : State R.D R.I) (t : Option DiagramForcing.Two → R.I) :=
  has e (t none) ∧ has e (t (some .lo)) ∧ has e (t (some .hi))

def outcome (x : R.Point) (m : R.P) (e : State R.D R.I) :=
  (∃ t i j, ready e t ∧ has e i ∧ has e j ∧
    (query x t i).holds m ∧ (query x t j).holds m ∧ i ≠ j) ∨
  ∃ i, has e i ∧ misses x m i

theorem record (u : stop x m) : Possible (outcome x m) := by
  rcases u with ⟨t,i,j,a,b,c⟩|k
  · have v := (Possible.haveAt (D:=R.D) (I:=R.I) (t none)).and
      ((Possible.haveAt (t (some .lo))).and (Possible.haveAt (t (some .hi))))
    exact (v.and ((Possible.haveAt i).and (Possible.haveAt j))).map
      fun _ ⟨w,r,s⟩ => .inl ⟨_,_,_,w,r,s,a,b,c⟩
  exact (Possible.choose k).map fun _ u => .inr u

def trial (x : R.Point) (e : State R.D R.I) :=
  ∃ m, (R.run.filter e).seen m ∧ outcome x m e

theorem trials (R : Frame S) :
    Possible (fun e => ∀ x, Used R.names e x → trial x e) := by
  apply liftName
  intro x h
  apply ((R.run.meet _ (denseTest h)).and
    (Possible.each fun m => Possible.given fun u : stop x m => record u)).map
  exact fun _ ⟨⟨m,a,c,d⟩,v⟩ => ⟨m,c,v m a d⟩

variable (h : Good R e)
open Material.Language (pair pair_eq)
theorem read (r : Used R.names e x) (a : ready e t) (b : has e i) :
    Basis.reads (R.run.filter e) (query x t i) ↔ Material.edge (h.read.see x)
      (pair (h.labAt (t none)) (h.labAt i))
      (pair (h.labAt (t (some .lo))) (h.labAt (t (some .hi)))) := by
  have u := h.pointUsed a.1
  have v := h.pointUsed b
  have c := h.pointUsed a.2.1
  have d := h.pointUsed a.2.2
  refine (h.read.belongs ((u.pair v h.read.shape).pair (c.pair d h.read.shape) h.read.shape) r).trans ?_
  rw [h.read.two (u.pair v h.read.shape) (c.pair d h.read.shape),h.read.two u v,h.read.two c d]
  exact Iff.rfl

def triple (a b c : R.I) : Option DiagramForcing.Two → R.I
  | none => a
  | some .lo => b
  | some .hi => c

variable [Material.Sets (R.V e)]
open Material (el)
theorem excludes (f : Family R e) (u : ∀ x, Used R.names e x → trial x e) :
    Material.Gap (h.sort true) h.parent := by
  intro y l
  obtain ⟨x,r,rfl⟩ := h.read.total y
  obtain ⟨m,z,⟨t,i,j,a,b,c,k,w,d⟩|⟨i,b,v,p⟩⟩ := u _ r
  · have s := l.inj ((read h r a b).mp ⟨m,z,k⟩) ((read h r a c).mp ⟨m,z,w⟩)
    exact d (h.distinct b c (pair_eq s).2)
  have o := (h.onSide f false _).mpr ⟨i,b,v,rfl⟩
  obtain ⟨w,t⟩ := (h.projection f).apply o
  have y := (h.projection f).dst t
  obtain ⟨a,k,g,rfl⟩ := (h.onSide f true _).mp y
  obtain ⟨w,d⟩ := l.apply (x:=pair (h.labAt a) (h.labAt i)) ⟨_,_,y,t,rfl⟩
  obtain ⟨r',s',l',m',rfl⟩ := Material.Sets.prod_mem.mp (l.dst d)
  obtain ⟨j,dj,gj,rfl⟩ := (h.onSide f _ _).mp l'
  obtain ⟨b',db,gb,rfl⟩ := (h.onSide f _ _).mp m'
  let w := triple a j b'
  obtain ⟨n,o,c⟩ := (read h r (t:=w) ⟨k,dj,db⟩ b).mpr d
  obtain ⟨r₀,_,l₀,h₀⟩ := (R.run.filter e).common _ _ z o
  refine p r₀ l₀ w ?_ ((query x w i).stronger h₀ c)
  rintro (_|(_|_))
  · exact g
  · exact gj
  exact gb

end Conflict
end Frame
end Suborder
end Setup
end
end DiagramStage.Construction
open DiagramStage.Construction.Setup.Suborder.Frame
#print axioms Conflict.excludes
#print axioms Conflict.trials
