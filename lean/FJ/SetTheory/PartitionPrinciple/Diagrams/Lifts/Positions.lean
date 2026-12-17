import FJ.SetTheory.PartitionPrinciple.Diagrams.Segments

/-!
A position consists of a root and a normal word out of the first
cut. Its horizontal coordinate is the last cut. Division at a later
root uses the actual change of alphabet from Routes.lean.
-/
namespace LiftedIntervals
open HorizontalProbe LiftedProbe ProbeWords DiagramAlignments
open Monoid
open Order (trans)
open scoped LiftedLetters
attribute [local instance] mode
noncomputable section

variable {P H : Type 1} [Monoid H] [Step H] [Bands H] [Data P H] [Original P H] [Plan P H]
  {d e g x y : H}

structure Position (P H : Type 1) [Monoid H] [Step H] [Bands H] [Data P H]
    [Original P H] [Plan P H] where
  root : H
  arc : Span P root
  origin : arc.left.val = 1

namespace Position
variable {p q r s : Position P H}

def endpt (p : Position P H) := p.arc.right.val

theorem bound (p : Position P H) : p.endpt ≤ p.root := p.arc.right.bound

def draw (p : Position P H) (h : x*p.root ≤ d) : Span P d :=
  p.arc.change ((⟨x,h⟩ : Shift p.root d).change P)

def widen (p : Position P H) (h : p.root ≤ d) : Span P d :=
  p.arc.change ((Shift.up h).change P)

def atRoot (p : Position P H) (h : p.root ≤ d) : Position P H :=
  ⟨d,p.widen h, (oneMul _).trans p.origin⟩

theorem drawStart (h : x*p.root ≤ d) : (p.draw h).left.val = x := by
  change x * p.arc.left.val = x
  rw [p.origin,mulOne]

theorem drawEnd (h : x*p.root ≤ d) : (p.draw h).right.val = x*p.endpt := rfl
theorem drawLen (h : x*p.root ≤ d) (k : x*p.root = d) :
    (p.draw h).size = p.arc.size :=
  Segment.changeLength (Shift.exactChange (P := P) ⟨x,h⟩ k) _

theorem widenStart (h : p.root ≤ d) : (p.widen h).left.val = 1 :=
  (oneMul _).trans p.origin

theorem widenEnd (h : p.root ≤ d) : (p.widen h).right.val = p.endpt := oneMul _
theorem widenLen (h : p.root ≤ d) : (p.widen h).size ≤ p.arc.size :=
  Segment.changeLen _ _

theorem same (p : Position P H) : p.widen Order.rfl = p.arc := Span.same _

theorem twice (h : p.root ≤ d) (k : d ≤ e) :
    (p.widen h).change ((Shift.up k).change P) = p.widen (trans h k) := by
  unfold widen
  rw [Span.twice]
  have u : (Shift.up h).after (Shift.up k) = Shift.up (trans h k) :=
    Shift.ext (oneMul _)
  rw [u]

theorem drawTwice (h : x*p.root ≤ d) (k : y*d ≤ e) :
    (p.draw h).change ((⟨y,k⟩ : Shift d e).change P) =
      p.draw (trans (leOfEq (assoc y x _)) (trans ((cancelLe _).mpr h) k)) :=
  Span.twice _ _ _

theorem widenDraw (h : p.root ≤ d) (k : x*d ≤ e) :
    (p.widen h).change ((⟨x,k⟩ : Shift d e).change P) =
      p.draw (trans ((cancelLe x).mpr h) k) := by
  unfold draw widen
  rw [Span.twice]
  have l : (Shift.up h).after ⟨x,k⟩ =
      (⟨x,trans ((cancelLe x).mpr h) k⟩ : Shift p.root e) := Shift.ext (mulOne _)
  rw [l]

theorem drawWiden (h : x*p.root ≤ d) (k : d ≤ e) :
    (p.draw h).change ((Shift.up k).change P) = p.draw (trans h k) := by
  unfold draw
  rw [Span.twice]
  have l : (⟨x,h⟩ : Shift p.root d).after (Shift.up k) = ⟨x,trans h k⟩ :=
    Shift.ext (oneMul _)
  rw [l]

theorem ext (h : p.root = q.root) (k : p.widen (leOfEq h) = q.arc) : p = q := by
  cases p with
  | mk x a i =>
    cases q with
    | mk y b j =>
      change x = y at h
      subst y
      have eq : a = b := (Span.same a).symm.trans k
      subst b; rfl

theorem eqDraw {h : x*p.root ≤ d} {k : x*q.root ≤ d} (a : x*p.root = d)
    (b : x*q.root = d) (e : p.draw h = q.draw k) : p = q := by
  have n := cancel (a.trans b.symm)
  apply ext n
  let u : Shift q.root d := ⟨x,k⟩
  apply Segment.changeEq (u.exactChange b)
  exact (widenDraw (leOfEq n) k).trans e

theorem eqWiden {h : p.root ≤ d} {k : q.root ≤ d}
    (a : p.root = d) (b : q.root = d) (e : p.widen h = q.widen k) : p = q :=
  eqDraw ((oneMul p.root).trans a) ((oneMul q.root).trans b) e

def Prefix (p q : Position P H) := ∃ h : p.root ≤ q.root, (p.widen h).Below q.arc

namespace Prefix
theorem prior (h : Prefix p q) : p.root ≤ q.root := h.choose

theorem inside (h : Prefix p q) : (p.widen h.prior).Below q.arc :=
  h.choose_spec

theorem endLe (h : Prefix p q) : p.endpt ≤ q.endpt :=
  trans (leOfEq (widenEnd h.prior).symm) (Segment.ends h.inside)

theorem sameEnd (h : Prefix p q) (k : q.endpt = p.endpt) :
    p.widen h.prior = q.arc :=
  Span.atSame h.inside (Cut.ext ((widenEnd _).trans k.symm))

theorem later (h : Prefix p q) (k : q.root ≤ d) :
    (p.widen (trans h.prior k)).Below (q.widen k) := by
  rw [←twice h.prior k]
  exact Segment.changeBelow _ h.inside

theorem comp (h : Prefix p q) (k : Prefix q r) : Prefix p r :=
  ⟨_,Segment.trans (h.later k.prior) k.inside⟩

theorem antisymm (h : Prefix p q) (k : Prefix q p) : p = q :=
  ext (Order.antisymm h.prior k.prior) (h.sameEnd (Order.antisymm k.endLe h.endLe))

theorem refl (p : Position P H) : Prefix p p :=
  ⟨Order.rfl,by rw [same]; exact Segment.refl _⟩
end Prefix

instance : Order (Position P H) where
  le := Prefix
  trans := Prefix.comp
  rfl := Prefix.refl _
  antisymm := Prefix.antisymm

theorem prior (h : p ≤ q) : p.root ≤ q.root := Prefix.prior h
theorem endLe (h : p ≤ q) : p.endpt ≤ q.endpt := Prefix.endLe h

theorem vertical (h : p ≤ q) (k : p ≤ r) (a : q.endpt = p.endpt) (b : q.root ≤ r.root) :
    q ≤ r := by
  have m := twice (prior h) b
  rw [Prefix.sameEnd h a] at m
  have e : q.widen b = p.widen (prior k) := m
  exact ⟨b,by rw [e]; exact Prefix.inside k⟩

theorem toRoot (h : p.root ≤ d) : p ≤ p.atRoot h :=
  ⟨h,Segment.refl _⟩

theorem widthRoot (h : p.root ≤ d) : (p.atRoot h).endpt = p.endpt := widenEnd h


/-- Read any suffix as a position at its own interval root. -/
theorem fromInterval (a : Span P d) :
    ∃ (q : Position P H) (h : a.left.val * q.root = d), q.draw (leOfEq h) = a := by
  let v := Shift.exactAt a.left.val a.left.rest
  have k : v.val * a.left.tail = d := a.left.rest
  have m : v.obj (Cut.first P _) = a.left := Cut.ext (mulOne _)
  obtain ⟨y,b⟩ := v.contains k a.right (show a.left ≤ a.right from steps a.arrow.val)
  obtain ⟨f,ha,_,e⟩ := Segment.changeAll (v.exactChange k) a m b
  exact ⟨⟨a.left.tail,f,congrArg Cut.val ha⟩,k,e⟩

theorem readAt (a : Span P d) (l : a.left.val = x) :
    ∃ (q : Position P H) (h : x * q.root = d), q.draw (leOfEq h) = a :=
  l ▸ fromInterval a

end Position
end
end LiftedIntervals
#print axioms LiftedIntervals.Position.fromInterval
#print axioms LiftedIntervals.Position.vertical
