import FJ.SetTheory.PartitionPrinciple.Models.Selection.SelectedRegister

/-! The register is a partial function in the interpreted structure.
Every actual member is reached at the identity translate. -/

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


namespace Register
variable {A : Type 1} {x : A → R.Point}


open Material.Language (pair pair_eq)
variable (h : Good R e) (w : Printed x e)
include w

theorem lookup (a b : R.V e) :
    Material.edge (h.read.see (catalogue x).name) a b ↔
      ∃ t : Tag x, ∃ g : R.G, has e t ∧ has e g ∧ (Event.down e.d).seen (g • t.p) ∧
        a = pair (h.read.num t) (h.labAt (g • t.i)) ∧ b = h.read.see (move g (x t.a)) := by
  have c (t : Tag x) (g : R.G) (u : has e t) (v : has e g) :
      h.read.see ((catalogue x).x (t,g)) = pair (h.read.num t) (h.labAt (g • t.i)) :=
    h.read.two (h.read.tag w.test.toDigits u) (h.pointUsed (w.index t u g v))
  refine (Picture.edges h w.graph (supported x (Classical.choice R.init)) a b).trans ?_
  constructor
  · rintro ⟨⟨t,g⟩,l,_,r,k,m⟩
    obtain ⟨u,v⟩ := (w.split t g).mp l
    exact ⟨t,g,u,v,r.2,k.trans (c t g u v),m⟩
  rintro ⟨t,g,u,v,d,y,z⟩
  exact ⟨(t,g),(w.split t g).mpr ⟨u,v⟩,trivial,⟨fun _ _ _ e => e.elim,d⟩,
    y.trans (c t g u v).symm,z⟩

variable [Material.Sets (R.V e)]
theorem single : Material.single (h.read.see (catalogue x).name) := by
  intro a b c s v
  obtain ⟨t,g,u,j,f,rfl,rfl⟩ := (lookup h w a b).mp s
  obtain ⟨r,l,k,m,a,z,rfl⟩ := (lookup h w _ c).mp v
  obtain ⟨b,d⟩ := pair_eq z
  cases h.read.num_inj w.test.toDigits u k b
  have y := h.distinct (w.index t u g j) (w.index t k l m) d
  obtain ⟨p,_,o,n⟩ := (Event.down e.d).common _ _ f a
  exact equal h ⟨Stock.translated _ t.old,w.name _ u _ j⟩
    ⟨Stock.translated _ t.old,w.name _ k _ m⟩ (function t o n y)

theorem cover (f : Sides R e) {s : A → Option R.C}
    (u : Used R.names e (node A s x)) :
    Material.Cover (h.sort false) (h.read.see (node A s x))
      (h.read.see (numbers R.C (Tag x))) (h.read.see (rankOrder R.C (Tag x)))
      (h.read.see (catalogue x).name) := by
  refine ⟨h.read.order w.test,single h w,?_⟩
  intro z l
  obtain ⟨i,k,_,rfl⟩ := (h.read.entry u z).mp l
  obtain ⟨t,b,rfl,d⟩ := w.put i k
  have y := w.index t b 1 w.one
  rw [Action.ident] at y
  refine ⟨_,_,(h.read.hasNumber w.test _).mpr ⟨t,b,rfl⟩,
    (h.inSide f _ _).mpr ⟨t.i,y,t.side,rfl⟩,
    (lookup h w _ _).mpr ⟨t,1,b,w.one,?_⟩⟩
  rw [Action.ident,Action.ident,move_one]
  exact ⟨d,rfl,rfl⟩

end Register
end Frame
end Suborder
end Setup
end
end DiagramStage.Construction
open DiagramStage.Construction.Setup.Suborder.Frame
#print axioms Register.cover
