import FJ.SetTheory.PartitionPrinciple.Models.Consequences.GroundCardinals
import FJ.SetTheory.PartitionPrinciple.Cardinals.FirstUncountable

/-! Identify the actual initial ordinal in the well-founded interpretation.
The retained predecessors form a transitive set of transitive sets. -/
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


variable {a : A}

theorem members (h : Good R e) (v : Digits R.C A e) (w : has e a) (z : R.V e) :
    z ∈ h.read.num a ↔ ∃ j : A, has e j ∧ Zermelo.earlier j a ∧ z = h.read.num j := by
  have k := h.read.tag v w
  unfold Reader.num
  rw [digit_eq a] at k ⊢
  refine (h.read.list k _).trans ?_
  constructor
  · rintro ⟨⟨j,t⟩,l,rfl⟩
    exact ⟨_,(v.before _ w j t).mp l,t,rfl⟩
  exact fun ⟨j,l,t,m⟩ => ⟨⟨j,t⟩,(v.before _ w j t).mpr l,m⟩

theorem transitiveNum (h : Good R e) (v : Digits R.C A e) (w : has e a) :
    TransitiveSet (h.read.num a) := by
  intro z b y t
  obtain ⟨j,r,s,rfl⟩ := (members h v w z).mp b
  obtain ⟨i,l,m,rfl⟩ := (members h v r y).mp t
  exact h.read.lt v w l (Zermelo.trans m s)

omit [ArraySize] [DiagramStage.Index μ] [Columns μ] in
theorem earlierKey {i : AboveSize A} {j : A → Prop} (b : Zermelo.earlier j i.key) :
    ∃ k : AboveSize A, k.key = j := by
  have c : Size A (Prior Zermelo.earlier j) := i.bound.via
    (fun t => ⟨t.val,Zermelo.trans t.property b⟩)
    (fun _ _ g => Subtype.ext (congrArg (fun t : Prior Zermelo.earlier i.key => t.val) g))
  exact ⟨⟨j,c⟩,rfl⟩

theorem transitiveNext (R : Frame S) (A : Type 1) :
    Possible (fun e => ∀ h : Good R e, TransitiveSet (successor h A)) := by
  have c := Possible.each (D:=R.D) (I:=R.I) fun i : AboveSize A =>
    Possible.each fun j => Possible.given fun t : Zermelo.earlier j i.key =>
      Possible.choose (earlierKey (i:=i) t)
  apply ((next R A).and c).map
  rintro e ⟨v,k⟩ h x u y m
  obtain ⟨i,d,rfl⟩ := (v.mem h x).mp u
  obtain ⟨j,l,r,rfl⟩ := (members h v.rank.toDigits (v.keep _ d) y).mp m
  obtain ⟨a,w,rfl⟩ := k i d _ l r
  exact (v.mem h _).mpr ⟨_,w,rfl⟩

theorem omegaOne (R : Frame S) :
    Possible (fun e => ∀ h : Good R e, ∀ [Sets (R.V e)] [Base (R.V e)],
      FirstUncountable (Stream.naturals h) (successor h GroundOmega)) := by
  apply ((Stream.standard R).and ((transitiveNext R GroundOmega).and
    ((next R GroundOmega).and ((transfer R GroundOmega).and
      ((uncountable R).and (listTest R.C GroundOmegaOne)))))).map
  rintro e ⟨s,t,v,j,n,l⟩ h _ _
  refine ⟨s.omegaModel h,t h,?_,?_,fun f => n h
    ((j h).fwd.trans (f.trans (s.equalIndices h).fwd)),
    (show WO (carrier h GroundOmegaOne) from ⟨_,h.read.order l⟩).down (j h).bwd,
    fun _ k b => (v.bound h k b).trans (s.equalIndices h).bwd⟩
  · intro x d
    obtain ⟨i,m,rfl⟩ := (v.mem h _).mp d
    exact transitiveNum h v.rank.toDigits (v.keep _ m)
  intro x d
  obtain ⟨i,m,rfl⟩ := (v.mem h _).mp d
  exact (v.segment i m h _ fun _ => (members h v.rank.toDigits (v.keep i m) _).mp).trans
    (s.equalIndices h).bwd

end Old

end Frame
end Suborder
end Setup
end
end DiagramStage.Construction
