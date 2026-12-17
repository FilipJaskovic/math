import FJ.SetTheory.PartitionPrinciple.Models.Selection.SelectedChart

/-! Vertical windows and the supply of labels with a prescribed
ideal of contractions. The ideal is read on every old contraction. -/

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

open Ground
variable [Capacity M] {p : R.D}


def window (b : Full q) : Ground.Window R.ground q (H q) where
  part r := back ((Setup.window (q:=q.val) b).part (up r))
    ((Setup.window b).below (up r))
  below r := (Setup.window b).below (up r)
  route := by
    intro r s e
    obtain ⟨x,y⟩ := (Setup.window (q:=q.val) b).route (r:=up r) (t:=up s) e
    exact ⟨x,separate.mpr y⟩
  moved g r := up_inj ((Setup.window b).moved (big g) (up r))

def parents (b : Full q) : Parents (window b) where
  parent i := i.1 = true
  retained r i a h := (Setup.parents b).retained (up r) (R.forget i) a h
  moves g i := (Setup.parents b).moves (big g) (R.forget i)

theorem flat (b : Full q) : (window b).flat v ↔
    (Setup.window b).flat (extend v) :=
  (hasUp (v:=v) (r:=(window b).part v.root)).symm

theorem attach (v : Vertex (Above q)) (f : M → labels N)
    (t : ∀ m, HasProfile S.ground (extend v) (f m)) :
    ∃ j : M → R.I, ∀ x, R.forget (j x) = f x :=
  ⟨fun m => R.lift (f m) (inside v.root.val
    ((t m _ Order.rfl).mp (extend v).top)),fun _ => rfl⟩

theorem spread (a : Full p) (b : Full q) (u : Along p q) : Spread (parents b) M := by
  have h := Setup.spread (p:=p.val) (q:=q.val) a b u
  constructor
  · intro v m
    obtain ⟨f,k,t⟩ := h.near (extend v) ((flat b).mp m)
    obtain ⟨j,e⟩ := attach v f (fun i => (t i).1)
    refine ⟨j,fun x y g => k ((e x).symm.trans ((congrArg R.forget g).trans (e y))),?_⟩
    intro i
    have z := t i
    rw [← e] at z
    exact ⟨profile.mpr z.1,z.2⟩
  intro v m
  obtain ⟨f,k,t⟩ := h.far (extend v) (fun e => m ((flat b).mpr e))
  obtain ⟨j,e⟩ := attach v f t
  refine ⟨j,fun x y g => k ((e x).symm.trans ((congrArg R.forget g).trans (e y))),?_⟩
  intro i
  apply profile.mpr
  rw [e]
  exact t _

end Frame
end Suborder
end Setup
end
end DiagramStage.Construction
#print axioms DiagramStage.Construction.Setup.Suborder.Frame.spread
