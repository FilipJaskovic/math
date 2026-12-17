import FJ.SetTheory.PartitionPrinciple.Models.Selection.SelectedTags

/-! One invariant graph takes a digit and a child label to the
corresponding translated name. -/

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


def catalogue (x : A → R.Point) : Picture R (Tag x × R.G) where
  used _ := True
  mark u := bareGuard (u.2 • u.1.p)
  x u := Tree.pair none (digit u.1) (point (u.2 • u.1.i))
  y u := move u.2 (x u.1.a)

theorem supported (x : A → R.Point) (q : R.Pos) : (catalogue x).Supported q where
  first _ _ := HS_pair _ (HS_constant _ _) (pointOld _)
  second u _ := Stock.translated u.2 u.1.old
  shift g _ := by
    rintro ⟨t,r⟩ _
    refine ⟨(t,g*r),trivial,?_,?_,?_⟩
    · change g • bareGuard (r • t.p) = bareGuard ((g*r) • t.p)
      rw [bareMove,Action.compose]
    · change move g (Tree.pair none (digit t) (point (r • t.i))) ≈ₜ
        Tree.pair none (digit t) (point ((g*r) • t.i))
      rw [move_pair,Action.compose]
      exact pair_match (move_constant _ _) (moveBadge _ _)
    change move g (move r (x t.a)) ≈ₜ move (g*r) (x t.a)
    rw [move_mul]

theorem equal [Material.Sets (R.V e)] (h : Good R e) {w z : R.Point}
    (u : Used R.names e w) (v : Used R.names e z) (a : w ≈ₜ z) :
    h.read.see w = h.read.see z := by
  apply Material.Sets.ext
  intro y
  obtain ⟨r,d,rfl⟩ := h.read.total y
  rw [← h.read.belongs d u,← h.read.belongs d v]
  have l : R.run.basis.mem r w = R.run.basis.mem r z :=
    (atoms R.board ArraySize.K).congr_mem atoms_move (Eqv.refl _) a
  rw [l]

structure Printed (x : A → R.Point) (e : State R.Pos R.I) : Prop where
  graph : (catalogue x).ready e
  test : ListTest R.C (Tag x) e
  split : combo e (Tag x) R.G
  index : ∀ t : Tag x, has e t → ∀ g : R.G, has e g → has e (g • t.i)
  name : ∀ t : Tag x, has e t → ∀ g : R.G, has e g → has₁ e (move g (x t.a))
  one : has e (1 : R.G)
  put : ∀ a : A, has e a →
    ∃ t : Tag x, has e t ∧ t.a = a ∧ (Event.down e.d).seen t.p

omit [Columns μ] in
theorem printTest (u : ∀ a, R.names.old (x a)) : Possible (Printed x) := by
  have t := Possible.each (D:=R.Pos) (I:=R.I) fun v : Tag x =>
    Possible.each fun g : R.G => (Possible.haveAt (g • v.i)).and (Possible.haveAt₁ (move g (x v.a)))
  apply ((catalogue x).prepare.and ((listTest R.C (Tag x)).and
    ((Event.Stage.combine (Tag x) R.G).and (t.and
      ((Possible.haveAt (1 : R.G)).and (Possible.each fun a => ready a (u a))))))).map
  rintro e ⟨g,b,c,h,d,k⟩
  exact ⟨g,b,c,fun v l r p => (h v l r p).1,fun v l r p => (h v l r p).2,d,k⟩

end Register
end Frame
end Suborder
end Setup
end
end DiagramStage.Construction
open DiagramStage.Construction.Setup.Suborder.Frame
#print axioms Register.printTest
#print axioms Register.equal
