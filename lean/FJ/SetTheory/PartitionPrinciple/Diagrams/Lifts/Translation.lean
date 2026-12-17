import FJ.SetTheory.PartitionPrinciple.Diagrams.Lifts.OldLifts

/-!
An inclusion of intervals has two parts, translation by x followed by
a possible increase of the root. Only the second part can identify arrows.
-/
namespace LiftedIntervals
open HorizontalProbe LiftedProbe DiagramAlignments OldStages
open Monoid Cones Data
open Order (trans)
attribute [local instance] mode

variable {P H : Type 1} [Monoid H] {d e g : H}

structure Shift {H : Type 1} [Monoid H] (d e : H) where
  val : H
  bound : val * d ≤ e

theorem At.sameEnds [Step H] [Data P H] [Original P H]
    {x y z w : Cut P d} {p : P} {f : Lift x y} {k : Lift z w}
    (e : x = z) (e' : y = w) (a : At f p) (b : At k p) : HEq f k := by
  subst z; subst w; exact heq_of_eq (a.unique b)

namespace Shift
theorem ext {u v : Shift d e} (h : u.val = v.val) : u = v := by
  cases u; cases v; cases h; rfl

def same (d : H) : Shift d d := ⟨1,leOfEq (oneMul _)⟩
def up (h : d ≤ e) : Shift d e := ⟨1,trans (leOfEq (oneMul _)) h⟩
def move (x d : H) : Shift d (x*d) := ⟨x,Order.rfl⟩
def exactAt (v : H) (h : v*d = e) : Shift d e := ⟨v,leOfEq h⟩

def after (u : Shift d e) (v : Shift e g) : Shift d g :=
  ⟨v.val * u.val, trans (leOfEq (assoc _ _ _))
    (trans ((cancelLe _).mpr u.bound) v.bound)⟩

variable (u : Shift d e) (v : Shift e g) {x y z : Cut P d}

def obj (x : Cut P d) : Cut P e :=
  ⟨u.val * x.val,trans ((cancelLe _).mpr x.bound) u.bound⟩

theorem order : u.obj x ≤ u.obj y ↔ x ≤ y := cancelLe _

theorem inj (h : u.obj x = u.obj y) : x = y :=
  Cut.ext (cancel (congrArg Cut.val h))

theorem tail (x : Cut P d) : x.tail ≤ (u.obj x).tail := by
  apply (Cut.via _).mpr
  change u.val * x.val * _ ≤ e
  rw [assoc,Cut.rest]
  exact u.bound

theorem afterObj (x : Cut P d) : (u.after v).obj x = v.obj (u.obj x) :=
  Cut.ext (assoc _ _ _)

theorem sameObj (x : Cut P d) : (same d).obj x = x := Cut.ext (oneMul _)

theorem tailExact (h : u.val * d = e) (x : Cut P d) : (u.obj x).tail = x.tail := by
  apply cancel (x := (u.obj x).val)
  rw [Cut.rest]
  change e = u.val * x.val * _
  rw [assoc,Cut.rest,h]

theorem contains (h : u.val * d = e) (a : Cut P e) (w : u.val ≤ a.val) :
    ∃ b, u.obj b = a := by
  obtain ⟨b,hb⟩ := leIff.mp w
  have l : u.val * b ≤ u.val * d := by rw [←hb,h]; exact a.bound
  exact ⟨⟨b,(cancelLe _).mp l⟩,Cut.ext hb.symm⟩

variable [Step H] [Data P H] [Original P H] {p q : P}
variable {f k : Lift x y}

omit [Original P H] in
theorem extend (a : Describes x y p) : Describes (u.obj x) (u.obj y) p := by
  refine ⟨?_,trans a.root (u.tail _)⟩
  change u.val * x.val * _ = u.val * y.val
  rw [assoc,a.endpt]

noncomputable def map (f : Lift x y) : Lift (u.obj x) (u.obj y) :=
  Quotient.lift (fun p => lift (u.extend p.property)) (by
    intro a b h
    exact (At.iff (ofLift _) (ofLift _)).mpr (later h.1 (u.tail _))) f

theorem mapAt (a : At f p) : At (u.map f) p := by
  obtain ⟨h,rfl⟩ := a
  exact ofLift (u.extend h)

theorem mapIdent (x : Cut P d) : u.map (ident x) = ident (u.obj x) := only _

theorem mapComp (f : Lift x y) (l : Lift y z) :
    u.map (comp f l) = comp (u.map f) (u.map l) := by
  obtain ⟨p,a⟩ := At.someRep f
  obtain ⟨q,b,h⟩ := a.compatible l
  exact (u.mapAt (a.compAt b h)).unique ((u.mapAt a).compAt (u.mapAt b) h)

theorem mapAfter (f : Lift x y) :
    HEq ((u.after v).map f) (v.map (u.map f)) := by
  obtain ⟨p,m⟩ := At.someRep f
  exact At.sameEnds (afterObj u v x) (afterObj u v y) ((u.after v).mapAt m)
    (v.mapAt (u.mapAt m))

/-- The old stages available after x have not changed. -/
def Stable (x : Cut P d) : Prop :=
  ∀ a : H, Step.prior a → a ≤ (u.obj x).tail → a ≤ x.tail

omit [Data P H] [Original P H] in
theorem stableExact (h : u.val * d = e) (x : Cut P d) : u.Stable x :=
  fun _ _ k => trans k (leOfEq (u.tailExact h x))

theorem mapInj (stable : u.Stable x) (eq : u.map f = u.map k) : f = k := by
  obtain ⟨p,h⟩ := At.someRep f
  obtain ⟨q,b⟩ := At.someRep k
  obtain ⟨r,xr,yr,ew,dr⟩ := (At.iff (u.mapAt h) (u.mapAt b)).mp eq
  exact (At.iff h b).mpr ⟨r,xr,yr,ew,stable _ (OldSystem.original r) dr⟩

theorem mapOnto (stable : u.Stable x) (l : Lift (u.obj x) (u.obj y)) : ∃ f, u.map f = l := by
  obtain ⟨p,h⟩ := At.someRep l
  have hp := h.valid.endpt
  change u.val * x.val * _ = u.val * y.val at hp
  rw [assoc] at hp
  have a : Describes x y p := ⟨cancel hp,stable _ (OldSystem.original p) h.valid.root⟩
  exact ⟨lift a,(u.mapAt (ofLift a)).unique h⟩

omit [Data P H] [Original P H] in
theorem stableBefore {s : H} (sym : Step.symbol s) (xz : x.val * s = z.val)
    (openEnd : ¬(u.obj z).val * Step.b ≤ e) : u.Stable x := by
  have e₁ : (u.obj x).val * s = (u.obj z).val := by
    change u.val * x.val * _ = u.val * z.val
    rw [assoc,xz]
  have bound := (Cut.via (u.obj x) (a := s)).mpr (trans (leOfEq e₁) (u.obj z).bound)
  have keep : Keeps s (u.obj x).tail := by
    apply Classical.byContradiction
    intro h
    have y := (Cut.via _).mp (exitSingle bound h)
    rw [←assoc,e₁] at y
    exact openEnd y
  intro a old h
  exact trans (keep.divisor sym old h)
    ((Cut.via x).mpr (trans (leOfEq xz) z.bound))

theorem stableAlong (stable : u.Stable x) (f : Lift x y) : u.Stable y := by
  obtain ⟨p,h⟩ := At.someRep f
  intro a old k
  apply (cancelLe (hor p)).mp
  rw [←Cut.step h.valid.endpt]
  apply stable _ (Step.multiply (Original.oldStep p) old)
  rw [Cut.step (u.mapAt h).valid.endpt]
  exact (cancelLe _).mpr k

end Shift
end LiftedIntervals


#print axioms LiftedIntervals.Shift.mapInj
#print axioms LiftedIntervals.Shift.stableBefore
