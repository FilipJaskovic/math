import FJ.SetTheory.PartitionPrinciple.Models.Consequences.GroundTables

/-! The ground successor of A, restricted to the retained digits. Each
proper initial segment still injects into the list for A. This direction
requires no assumption that selecting a substructure preserves cardinals. -/
namespace DiagramStage.Construction
open LiftedProbe (Order)
open HorizontalProbe (Monoid)
open DiagramStage.System (source endpt root)
open DiagramForcing DiagramSelection LocalClasses
open Ground (Above)
noncomputable section

variable [ArraySize] {μ N : Type 1} [DiagramStage.Index μ] [Columns μ]

open CountableGround.Closure
namespace Setup
variable {S : Setup μ N}
namespace Suborder

namespace Frame
variable {R : Frame S}

open CountableGround Event SymmetricTree Tree Name Event.Stage
open ProductName SymmetricTree.Stock
variable {e : State R.D R.I} {p q : R.D} {i j : R.I}

open Material Material.Cardinals
open Material.Language (pair pair_eq)
namespace Old
variable {A B L : Type 1}


def nextList (R : Frame S) (A : Type 1) : R.Point :=
  Name.all fun a : AboveSize A => digit a.key

theorem nextOld (R : Frame S) (A : Type 1) : R.names.old (nextList R A) :=
  ⟨⟨[],fun g _ => Tree.same (fun a : AboveSize A => move_constant g (ordinal a.key))⟩,
    fun a => HS_constant _ (ordinal a.key)⟩

def successor (h : Good R e) (A : Type 1) := h.read.see (nextList R A)

structure Next (R : Frame S) (A : Type 1) (e : State R.D R.I) : Prop where
  rank : ListTest R.C (A → Prop) e
  list : has₁ e (nextList R A)
  keep : ∀ a : AboveSize A, has e a → has e a.key
  segment : ∀ a : AboveSize A, has e a → ∀ h : Good R e, ∀ [Sets (R.V e)], ∀ X : R.V e,
    (∀ z, z ∈ X → ∃ i, has e i ∧ Zermelo.earlier i a.key ∧ z = h.read.num i) →
      X ≼ carrier h A

theorem next (R : Frame S) (A : Type 1) : Possible (Next R A) := by
  have t := Possible.each fun a : AboveSize A => (Possible.haveAt a.key).and
    (translate R (P:=fun i => Zermelo.earlier i a.key) a.bound)
  apply ((listTest R.C (A → Prop)).and ((Possible.haveAt₁ (nextList R A)).and t)).map
  exact fun _ ⟨d,y,c⟩ => ⟨d,y,fun _ k => (c _ k).1,fun _ k => (c _ k).2⟩

namespace Next
variable (t : Next R A e) (h : Good R e)
include t

theorem mem (z : R.V e) :
    z ∈ successor h A ↔ ∃ i : AboveSize A, has e i ∧ z = h.read.num i.key :=
  h.read.list ⟨nextOld R A,t.list⟩ z

variable [Sets (R.V e)] [Base (R.V e)]

theorem bound {T : R.V e} (o : WO T) (b : ¬successor h A ≼ T) : T ≼ carrier h A := by
  have s : sub (successor h A) (carrier h (A → Prop)) := by
    intro z w
    obtain ⟨i,d,rfl⟩ := (t.mem h _).mp w
    exact (h.read.hasNumber t.rank _).mpr ⟨_,t.keep i d,rfl⟩
  obtain ⟨a,v,u⟩ := asSegment (orderSub (h.read.order t.rank) s) o b
  obtain ⟨i,c,rfl⟩ := (t.mem h _).mp v
  apply u.bwd.trans (t.segment i c h _ ?_)
  intro z w
  obtain ⟨j,d,rfl⟩ := (t.mem h _).mp (mem_seg.mp w).1
  refine ⟨_,t.keep j d,?_,rfl⟩
  exact Classical.byContradiction (fun n => (mem_seg.mp w).2
    ((h.read.ordered t.rank (t.keep i c) (t.keep j d)).mpr n))

end Next

end Old

end Frame
end Suborder
end Setup
end
end DiagramStage.Construction
