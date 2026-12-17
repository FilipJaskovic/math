import FJ.SetTheory.PartitionPrinciple.Diagrams.Lifts.Continuity

/-!
A diagram system at an arbitrary stage, independent of the current
presentation. Positions have a root and a horizontal endpoint. Products
represent composition only when the indicated inequality holds.
-/
namespace DiagramStage
open LiftedProbe HorizontalProbe
open Monoid
open Order (trans)

def Composable {P T : Type 1} [Monoid T] (endpt root : P → T) (p q : P) : Prop :=
  root p ≤ endpt p * root q

class System (P : Type 1) (T : outParam (Type 1)) [Order P] [Mul P] [Monoid T] where
  endpt : P → T
  root : P → T
  bound : ∀ p, endpt p ≤ root p
  hor : ∀ {p q}, p ≤ q → endpt p ≤ endpt q
  active : ∀ {p q}, p ≤ q → root p ≤ root q
  vertical : ∀ {p q r}, p ≤ q → p ≤ r → endpt q = endpt p → root q ≤ root r → q ≤ r
  identity : P
  top : endpt identity = 1
  base : root identity = 1
  initial : ∀ p, identity ≤ p
  unit : ∀ p, identity * p = p
  restrictTo : ∀ {p d}, root p ≤ d → ∃ q, p ≤ q ∧ endpt q = endpt p ∧ root q = d
  mulEnd : ∀ {p q}, Composable endpt root p q → endpt (p*q) = endpt p * endpt q
  mulRoot : ∀ {p q}, Composable endpt root p q → root (p*q) = endpt p * root q
  extend : ∀ {p q}, Composable endpt root p q → p ≤ p*q
  divide : ∀ {p r}, p ≤ r → ∃ q, Composable endpt root p q ∧ r = p*q
  order : ∀ {p q r}, Composable endpt root p q → Composable endpt root p r →
    (p*q ≤ p*r ↔ q ≤ r)
  sameLeft : ∀ {p q r}, p ≤ q → endpt q = endpt p → Composable endpt root p r →
    Composable endpt root q r → p*r = q*r
  assoc : ∀ {p q r}, Composable endpt root p q → Composable endpt root q r →
    Composable endpt root p (q*r) → Composable endpt root (p*q) r ∧ (p*q)*r = p*(q*r)
  joins : ∀ {p q}, Compatible p q →
    ∃ j, Join p q j ∧ Join (endpt p) (endpt q) (endpt j)

namespace System
open HorizontalWords (div mulDiv)
variable {P T : Type 1} [Order P] [Mul P] [Monoid T] [System P T]
variable {p q r f : P} {a b c : T}

abbrev fits (p q : P) := Composable endpt root p q
def into (a : T) (p : P) := a ≤ root p

/-- A position into D_a has a unique source parameter b. -/
noncomputable def source (p : P) := div (bound p)

theorem sourceEq (p : P) : endpt p * source p = root p := mulDiv _

theorem fitsIff : fits p q ↔ into (source p) q := by
  change root p ≤ endpt p * root q ↔ source p ≤ root q
  rw [←sourceEq,cancelLe]

theorem prodSource (h : fits p q) : source (p*q) = source q := by
  apply Monoid.cancel (x := endpt (p*q))
  rw [sourceEq,mulRoot h,mulEnd h,Monoid.assoc,sourceEq]

theorem whole {p : P} (e : endpt p = 1) : p ≤ q ↔ root p ≤ root q :=
  ⟨active,fun h => vertical (initial p) (initial q) (e.trans top.symm) h⟩

theorem idAt (d : T) : ∃ p : P, endpt p = 1 ∧ root p = d := by
  have k : root (identity : P) ≤ d := by rw [base]; exact HorizontalProbe.initial _
  obtain ⟨p,_,e,l⟩ := restrictTo k
  exact ⟨p,e.trans top,l⟩

theorem unique {p q : P} (x : endpt p = 1) (y : endpt q = 1) (h : root p = root q) :
    p = q :=
  Order.antisymm ((whole x).mpr (leOfEq h)) ((whole y).mpr (leOfEq h.symm))

theorem cancel (h : fits p q) (k : fits p r) (l : p*q = p*r) : q = r :=
  Order.antisymm ((order h k).mp (leOfEq l)) ((order k h).mp (leOfEq l.symm))

theorem leftUnit (e : endpt p = 1) (h : fits p q) : p*q = q := by
  have a : fits identity q := by
    unfold fits Composable
    rw [base]
    exact HorizontalProbe.initial _
  exact (sameLeft (initial p) (e.trans top.symm) a h).symm.trans (unit _)

theorem rightUnit (e : endpt q = 1) (r : root q = source p) : p*q = p := by
  have h : fits p q := fitsIff.mpr (leOfEq r.symm)
  have a : endpt (p*q) = endpt p := by rw [mulEnd h,e,mulOne]
  have b : root (p*q) = root p := by rw [mulRoot h,r,sourceEq]
  exact Order.antisymm (vertical (extend h) Order.rfl a (leOfEq b)) (extend h)

theorem image (p r : P) : p ≤ r ↔ ∃ q, into (source p) q ∧ p*q = r := by
  constructor
  · intro h
    obtain ⟨q,t,rfl⟩ := divide h
    exact ⟨q,fitsIff.mp t,rfl⟩
  rintro ⟨q,h,rfl⟩
  exact extend (fitsIff.mpr h)

theorem quotient (h : p ≤ r) (e : endpt r = endpt p) :
    ∃ q, fits p q ∧ endpt q = 1 ∧ p*q = r := by
  obtain ⟨q,t,rfl⟩ := divide h
  exact ⟨q,t,Monoid.cancel ((mulEnd t).symm.trans (e.trans (mulOne _).symm)),rfl⟩
end System
end DiagramStage


namespace LiftedIntervals
open HorizontalProbe LiftedProbe ProbeWords DiagramAlignments
open Monoid
open Order (trans)
open scoped LiftedLetters
attribute [local instance] mode
noncomputable section

variable {P H : Type 1} [Monoid H] [Step H] [Bands H] [Data P H] [Original P H] [Plan P H]
  {d e g x y : H}
open Data

namespace Position

theorem allWhenVertical {p q : Position P H} (h : p.endpt = 1) (k : p.root ≤ q.root) :
    p ≤ q := by
  refine ⟨k,?_⟩
  have e : (p.widen k).left = (p.widen k).right :=
    Cut.ext ((widenStart _).trans ((widenEnd k).trans h).symm)
  have l : (p.widen k).left = q.arc.left := Cut.ext ((widenStart _).trans q.origin.symm)
  rw [Span.loop _ e,l]
  exact (Segment.Link.atStart q.arc).left

def first (P : Type 1) [Data P H] [Original P H] [Plan P H] :=
  old (Original.idP : P)

theorem firstEnd (P : Type 1) [Data P H] [Original P H] [Plan P H] :
    (first P).endpt = 1 := (oldHor _).trans Original.horId

theorem firstRoot (P : Type 1) [Data P H] [Original P H] [Plan P H] :
    (first P).root = 1 := Original.actId

theorem firstFit (p : Position P H) : Fits (first P) p := by
  change (first P).root ≤ (first P).endpt * p.root
  rw [firstRoot]
  exact initial _

theorem firstBefore (p : Position P H) : first P ≤ p := by
  apply allWhenVertical (firstEnd P)
  rw [firstRoot]
  exact initial _

theorem firstMul (p : Position P H) : first P * p = p := by
  have a : first P * first P = first P :=
    (oldMul (starts (Original.idP : P))).symm.trans (congrArg old (Original.unit _))
  have t := (Algebra.assocFit (firstFit (first P)) (firstFit p) (firstFit (first P * p))).2
  rw [a] at t
  exact Joins.cancel (multiply (firstFit (first P * p)))
    (by rw [←t]; exact multiply (firstFit p))

/-- This is the same signature as the input for another step. -/
@[instance_reducible] def system (P : Type 1) [Data P H] [Original P H] [Plan P H] :
    DiagramStage.System (Position P H) H where
  endpt := endpt
  root := root
  bound := bound
  hor := endLe
  active := prior
  vertical := vertical
  identity := first P
  top := firstEnd P
  base := firstRoot P
  initial := firstBefore
  unit := firstMul
  restrictTo h := ⟨_,toRoot h,widthRoot h,rfl⟩
  mulEnd h := (multiply h).ends
  mulRoot h := (multiply h).root
  extend h := (multiply h).left
  divide h := Algebra.factor h
  order h k := (multiply h).order (multiply k)
  sameLeft h k e f := Algebra.sameLeft h k e f
  assoc := assocFit
  joins h := (cones P).intersection h

end Position
end
end LiftedIntervals
#print axioms LiftedIntervals.Position.system
