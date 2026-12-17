import FJ.SetTheory.PartitionPrinciple.Diagrams.Lifts.Geometry

/-!
On a change of root an open generator either stays open at its
translated level, or closes with the terminal coefficient. Both
formulas respect the transition maps, including when those maps
are not injective.
-/
namespace LiftedIntervals
open LiftedProbe DiagramAlignments HorizontalProbe
open Monoid Cones Data Plan
open LiftedLetters (OldMap Symbol Gate ofEntry changeUnique)
open Order (trans)
open scoped LiftedLetters
attribute [local instance] mode
noncomputable section
variable {P H : Type 1} [Monoid H] [Step H] {d e g : H}
variable {x y z : Cut P d}

namespace Shift
variable (u : Shift d e) (v : Shift e g)

omit [Step H] in
theorem path {s : H} (k : x.val * s = y.val) :
    (u.obj x).val * s = (u.obj y).val := by
  change u.val * x.val * _ = u.val * y.val
  rw [assoc,k]

theorem band (h : Band x y) : Band (u.obj x) (u.obj y) :=
  let ⟨_,l,k⟩ := h; ⟨_,l,u.path k⟩

theorem ends (a : Ended x) : Ended (u.obj x) := by
  change u.val * x.val * Step.b ≤ e
  rw [assoc]
  exact trans ((cancelLe _).mpr a) u.bound

theorem endsIff (h : u.val * d = e) (x : Cut P d) : Ended (u.obj x) ↔ Ended x := by
  constructor
  · intro k
    change u.val * x.val * Step.b ≤ e at k
    rw [assoc] at k
    exact (cancelLe _).mp (trans k (leOfEq h.symm))
  exact u.ends

theorem tipEq (a : Ended x) : u.obj (tip x) = tip (u.obj x) :=
  Cut.ext ((u.path (tipVal a).symm).symm.trans (tipVal (u.ends a)).symm)

variable [Data P H] [Original P H] [Plan P H]

def carry (h : ¬Ended (u.obj z)) (i : Node z) : Node (u.obj z) :=
  ⟨i.level,u.obj i.cut,i.op,u.path i.route,h⟩

theorem follows {i j : Node z} (h : ¬Ended (u.obj z)) (a : i.Follows j) :
    (u.carry h i).Follows (u.carry h j) :=
  ⟨a.le, u.path a.path⟩

theorem mapNext {i j : Node z} (h : ¬Ended (u.obj z)) (a : i.Follows j) :
    u.map (Node.next a) = Node.next (u.follows h a) :=
  (u.mapAt (ofLift (Node.incDesc a))).unique (ofLift _)

theorem finalDesc (h : Ended (u.obj z)) (i : Node z) :
    Describes (u.obj i.cut) (tip (u.obj z)) (terminal P i.level) := by
  constructor
  · rw [termEnd,←assoc,u.path i.route,tipVal h]
  · rw [termRoot,Cut.via,←assoc,u.path i.route]
    exact h

def last (h : Ended (u.obj z)) (i : Node z) := lift (u.finalDesc h i)

theorem mapLast (h : Ended (u.obj z)) {i j : Node z} (a : i.Follows j) :
    u.last h i = comp (u.map (Node.next a)) (u.last h j) := by
  have q : Fits (inc P a.le) (terminal P j.level) := factorFits (mono a.le) (under j.level)
  have m := (u.mapAt (ofLift (Node.incDesc a))).compAt (ofLift (u.finalDesc h j)) q
  rw [←incTerm a.le] at m
  exact (ofLift (u.finalDesc h i)).unique m

variable [Bands H]

def oldMap (P : Type 1) [Data P H] [Original P H] [Plan P H] :
    OldMap (Cut P d) (Cut P e) where
  obj := u.obj
  arr := u.map
  units := u.mapIdent
  compose := u.mapComp
  bands := u.band
  ends := u.ends
  tip := u.tipEq
  bridges a := At.sameEnds rfl (u.tipEq a) (u.mapAt (ofLift (bridgeDesc a)))
    (ofLift (bridgeDesc (u.ends a)))

def keep (h : ¬Ended (u.obj z)) : (u.oldMap P).Route z :=
  .keep (u.carry h) (fun i => ident (u.obj i.cut)) (u.follows h) (by
    intro i j a
    change comp (ident _) (Node.next (u.follows h a)) =
      comp (u.map (Node.next a)) (ident _)
    rw [compLeft,compRight,mapNext u h a])

open Classical in
def routes (z : Cut P d) : (u.oldMap P).Route z :=
  if h : Ended (u.obj z) then .close h (u.last h) (u.mapLast h) else u.keep h

def change (P : Type 1) [Data P H] [Original P H] [Plan P H] :=
  (u.oldMap P).change u.routes

abbrev send (p : Symbol x y) : Symbol (u.obj x) (u.obj y) :=
  (u.change P).symbol p

def basis (i : Node z) : Symbol i.cut z :=
  Symbol.fresh (ofEntry ⟨i,ident _⟩)

theorem basisImage (i : Node z) :
    u.send (basis i) = (u.routes z).tail i :=
  OldMap.Route.generator (u.routes z) i

theorem stays (h : ¬Ended (u.obj z)) (i : Node z) :
    u.send (basis i) = basis (u.carry h i) := by
  rw [basisImage]
  simp only [routes,dif_neg h]
  rfl

theorem closes (h : Ended (u.obj z)) (i : Node z) :
    u.send (basis i) = Symbol.closed (u.band ⟨_,newPos i.level,i.route⟩) h (u.last h i) := by
  rw [basisImage]
  simp only [routes,dif_pos h]
  rfl


/-- Two closed letters over the same interval with coefficients
represented by the same old position agree. -/
def Coeff (p : Symbol x y) (a : P) : Prop :=
  ∃ (z : Cut P d) (b : Lift y z) (c : Lift x z), Gate p b c ∧ At c a

theorem sameCoeff {x' y' : Cut P d} {p : Symbol x y} {q : Symbol x' y'} {a : P}
    (xx : x = x') (yy : y = y') (hp : Coeff p a) (hq : Coeff q a) : HEq p q := by
  subst x'; subst y'
  obtain ⟨_,_,_,u,e⟩ := hp
  obtain ⟨_,_,_,w,f⟩ := hq
  cases u; cases w
  cases e.unique f
  rfl

theorem coeffMap {p : Symbol x y} {a : P} (h : Coeff p a) : Coeff (u.send p) a := by
  obtain ⟨z,b,c,k,l⟩ := h
  exact ⟨u.obj z,u.map b,u.map c,(u.change P).survives k,u.mapAt l⟩

theorem finalCoeff (h : Ended (u.obj z)) (i : Node z) :
    Coeff (u.send (basis i)) (terminal P i.level) := by
  rw [u.closes h]
  exact ⟨_,_,_,Gate.cross _ _ _,ofLift (u.finalDesc h i)⟩

theorem basisHEq {i : Node x} {j : Node y} (xy : x = y) (same : i.cut = j.cut)
    (level : i.level = j.level) : HEq (basis i) (basis j) := by
  subst y
  have e : i = j := by
    cases i; cases j
    cases level; cases same; rfl
  cases e; rfl

theorem sameBasis (i : Node z) :
    HEq ((same d).send (basis i)) (basis i) := by
  have h : ¬Ended ((same d).obj z) := by rw [sameObj]; exact i.notYet
  rw [stays _ h]
  exact basisHEq (sameObj _) (sameObj _) rfl

theorem sendBasis (i : Node z) :
    HEq ((u.after v).send (basis i)) (v.send (u.send (basis i))) := by
  by_cases h : Ended ((u.after v).obj z)
  · refine sameCoeff (afterObj _ _ _) (afterObj _ _ _) ((u.after v).finalCoeff h i) ?_
    by_cases m : Ended (u.obj z)
    · exact v.coeffMap (u.finalCoeff m i)
    rw [u.stays m]
    rw [afterObj] at h
    exact v.finalCoeff h _
  have b : ¬Ended (v.obj (u.obj z)) := by rwa [←afterObj]
  have m : ¬Ended (u.obj z) := fun k => b (v.ends k)
  rw [stays _ h,stays u m]
  refine HEq.trans ?_ (heq_of_eq (stays v b (u.carry m i)).symm)
  exact basisHEq (afterObj _ _ _) (afterObj _ _ _) rfl

theorem changeAfter : (u.after v).change P = (u.change P).thenMap (v.change P) := by
  apply changeUnique
  exact ⟨funext (afterObj u v),fun f => mapAfter u v f,fun i => sendBasis u v i⟩

theorem changeId : (same d).change P = ProbeWords.Change.id (Cut P d) := by
  apply changeUnique
  refine ⟨funext sameObj,?_,fun i => sameBasis i⟩
  intro x y f
  obtain ⟨p,h⟩ := At.someRep f
  exact At.sameEnds (sameObj x) (sameObj y) ((same d).mapAt h) h

end Shift
end
end LiftedIntervals
#print axioms LiftedIntervals.Shift.changeAfter
#print axioms LiftedIntervals.Shift.changeId
