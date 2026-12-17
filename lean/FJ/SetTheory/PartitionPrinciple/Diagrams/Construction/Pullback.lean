import FJ.SetTheory.PartitionPrinciple.Diagrams.Construction.Patterns

/-! For the final schedule it is enough to test validity only at the
instant of insertion. Pull a valid prescription back along an arbitrary
stage embedding containing its data. No claim about extension of
equivalence relations on a larger set is needed for this step. -/
namespace DiagramStage
open LiftedProbe HorizontalProbe HorizontalWords
open Order (trans)
open DiagramStage.System (endpt root fits)
noncomputable section

variable {P Q R T U V : Type 1} [Monoid T] [Order P] [Mul P] [System P T]
  [Monoid U] [Order Q] [Mul Q] [System Q U]
  [Monoid V] [Order R] [Mul R] [System R V]

open MergerWords
open DiagramForcing (Frame Builds)
open DiagramStage.System (source)
variable {L : Type 1}

namespace Pass
variable (u : Pass P Q)

theorem commonRight {a b x y : T} :
    (∃ w, u.low.run x = u.low.run a * w ∧ u.low.run y = u.low.run b * w) ↔
      ∃ w, x = a*w ∧ y = b*w := by
  constructor
  · rintro ⟨v,l,r⟩
    obtain ⟨w,h⟩ := Monoid.leIff.mp (u.low.cmp.mp (Monoid.leIff.mpr ⟨v,l⟩))
    have e : v = u.low.run w :=
      Monoid.cancel (l.symm.trans ((congrArg _ h).trans (u.mul _ _)))
    exact ⟨w,h,u.low.inj (by rw [r,e,u.mul])⟩
  rintro ⟨w,rfl,rfl⟩
  exact ⟨_,u.mul _ _,u.mul _ _⟩

theorem commonArrow {a b x y : P} (t : source a = source b) :
    (∃ w, fits (u.high.run a) w ∧ u.high.run x = u.high.run a * w ∧
      u.high.run y = u.high.run b * w) ↔ ∃ w, fits a w ∧ x = a*w ∧ y = b*w := by
  have f : ∀ w, fits a w → fits b w := by
    intro w
    rw [System.fitsIff,System.fitsIff,t]
    exact id
  constructor
  · rintro ⟨v,k,l,r⟩
    have s := u.high.cmp.mp (trans (System.extend k) (leOfEq l.symm))
    obtain ⟨w,h,e⟩ := System.divide s
    have g : v = u.high.run w := System.cancel k (u.allowed.mpr h)
      (l.symm.trans ((congrArg _ e).trans (u.prod h)))
    exact ⟨w,h,e,u.high.inj (by rw [r,g,u.prod (f _ h)])⟩
  rintro ⟨w,h,rfl,rfl⟩
  exact ⟨_,u.allowed.mpr h,u.prod h,u.prod (f _ h)⟩

end Pass

namespace Pattern
variable {u : Pass P Q} {B : Pattern L P T} {A : Attachment L Q U} {i j : L}
  (h : (B.send u).Fits A)

namespace Fits

def parentsAt : Prescription L T where
  eqv := ⟨fun p q => A.parent.atPoint p.1 (u.low.run p.2) =
    A.parent.atPoint q.1 (u.low.run q.2),⟨fun _ => rfl,Eq.symm,Eq.trans⟩⟩
  inside := fun k => u.low.inj (A.parent.inside (A.parent.equal.mp k))
  meet := by
    intro i j x y k
    have a := ((h.parents i j _ _).mp (A.parent.equal.mp k)).1
    refine ⟨B.first i j,B.second i j,?_⟩
    intro x y
    change A.parent.atPoint _ _ = A.parent.atPoint _ _ ↔ _
    rw [A.parent.equal,h.parents]
    exact ⟨fun k => u.commonRight.mp k.2,fun k => ⟨a,u.commonRight.mpr k⟩⟩


def label (x : Place P B.start) : Place Q A.start :=
  ⟨x.index,u.high.run x.val,by rw [h.level,u.active]; exact u.low.mono x.ok⟩

def childrenAt : Setoid (Place P B.start) where
  r x y := A.rel.r (h.label x) (h.label y)
  iseqv := ⟨fun _ => A.rel.iseqv.refl _,A.rel.iseqv.symm,A.rel.iseqv.trans⟩

include h in
theorem rootAt {p : P} (k : A.start i ≤ root (u.high.run p)) : B.start i ≤ root p := by
  rw [h.level,u.active] at k
  exact u.low.cmp.mp k

theorem smallJoint (v : B.joint i j) :
    ∃ c : Joint h.parentsAt B.start h.childrenAt i j,
      c.l = B.left i j ∧ c.r = B.right i j := by
  obtain ⟨d,l,r⟩ := h.on i j v
  change d.l = u.high.run (B.left i j) at l
  change d.r = u.high.run (B.right i j) at r
  have f : source (B.left i j) = source (B.right i j) := by
    apply u.low.inj
    rw [← u.number,←u.number,← l,← r,d.domain]
  refine ⟨⟨B.left i j,B.right i j,h.rootAt (l ▸ d.li),h.rootAt (r ▸ d.rj),f,?_,?_⟩,rfl,rfl⟩
  · intro x y
    rw [h.parentsAt.equal]
    change A.parent.atPoint _ _ = A.parent.atPoint _ _ ↔ _
    rw [d.parents,l,r,u.upper,u.upper]
    exact u.commonRight
  intro p q a b
  change A.rel.r (h.label ⟨_,p,a⟩) (h.label ⟨_,q,b⟩) ↔ _
  refine (d.leaves (h.label ⟨_,p,a⟩).ok (h.label ⟨_,q,b⟩).ok).trans ?_
  rw [l,r]
  exact u.commonArrow f

def pull : Attachment L P T where
  start := B.start
  parent := h.parentsAt
  rel := h.childrenAt
  own k := u.high.inj (A.own k)
  meet k := ⟨(h.smallJoint (h.all k)).choose⟩

theorem lower : B.Fits h.pull where
  level _ := rfl
  parents := by
    intro i j x y
    change A.parent.atPoint i (u.low.run x) = A.parent.atPoint j (u.low.run y) ↔ _
    rw [A.parent.equal,h.parents]
    exact and_congr_right (fun _ => u.commonRight)
  on _ _ k := h.smallJoint k
  all k := h.all k

end Fits


theorem reflect (l : (B.send u).Valid) : B.Valid := by
  obtain ⟨a,k⟩ := l
  exact ⟨k.pull,k.lower⟩

/-- Fulfilling all valid patterns suffices for all placements of this arity. -/
theorem builds (s : ∀ D : Pattern L P T, D.Valid → Nonempty D.Solution) :
    Builds P T L := by
  intro a
  obtain ⟨d,k⟩ := coded a
  obtain ⟨m⟩ := s d ⟨a,k⟩
  exact ⟨m.frame k⟩

end Pattern
end
end DiagramStage

#print axioms DiagramStage.Pattern.reflect
#print axioms DiagramStage.Pattern.builds
