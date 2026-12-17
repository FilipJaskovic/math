import FJ.SetTheory.PartitionPrinciple.Diagrams.Alignments
import FJ.SetTheory.PartitionPrinciple.Diagrams.Lifts.Restriction

/-!
Old lifts at a possibly new root. A prefix test is witnessed by an
actual old restriction. Computing when two old lifts first become
compatible uses only the old join and the horizontal join of roots.
-/
namespace OldStages
open LiftedProbe DiagramAlignments Data
open Horizontal (old)
open Order (trans)
open Cones

variable {P H : Type 1} [Horizontal H] [Data P H]

class OldSystem (P : Type 1) (H : outParam (Type 1)) [Horizontal H] [Data P H]
    extends Cones P H where
  original : ∀ p : P, old (act p)
  extend : ∀ {p : P} {d : H}, old d → act p ≤ d →
    ∃ z, p ≤ z ∧ hor z = hor p ∧ act z = d

def divAt (d : H) (p q : P) : Prop :=
  ∃ z, p ≤ z ∧ q ≤ z ∧ hor z = hor q ∧ act z ≤ d

def commonAt (d : H) (p q : P) : Prop :=
  ∃ z, p ≤ z ∧ q ≤ z ∧ act z ≤ d

variable [OldSystem P H]
variable {p q t u : P} {d r : H}

omit [OldSystem P H] in
theorem divRefl (h : act p ≤ d) : divAt d p p :=
  ⟨p,Order.rfl,Order.rfl,rfl,h⟩

omit [OldSystem P H] in
theorem later (h : divAt d p q) (e : d ≤ r) : divAt r p q :=
  let ⟨z,x,y,f,g⟩ := h
  ⟨z,x,y,f,trans g e⟩

theorem divAtIff : divAt d p q ↔ hor p ≤ hor q ∧ commonAt d p q := by
  constructor
  · rintro ⟨z,x,y,e,h⟩
    exact ⟨e ▸ horiz x,z,x,y,h⟩
  · rintro ⟨e,z,x,y,h⟩
    obtain ⟨a,j,k⟩ := intersection ⟨z,x,y⟩
    exact ⟨a,j.left,j.right,k.lowerOfLe e,trans (active (j.least x y)) h⟩

/-- Two vertical restrictions can be compared at a common old stage.
The second branch may contain further horizontal steps. -/
theorem moveUp {a b : P} (qa : q ≤ a) (qb : q ≤ b) (ea : hor a = hor q)
    (da : act a ≤ d) (db : act b ≤ d) :
    ∃ w, a ≤ w ∧ b ≤ w ∧ hor w = hor b ∧ act w ≤ d := by
  obtain ⟨v,j⟩ := Horizontal.join ⟨d,da,db⟩
  have ov := Horizontal.oldJoin j (OldSystem.original a) (OldSystem.original b)
  obtain ⟨w,bw,ew,vw⟩ := OldSystem.extend ov j.right
  have aw := vertical qa (trans qb bw) ea (trans j.left (leOfEq vw.symm))
  exact ⟨w,aw,bw,ew,trans (leOfEq vw) (j.least da db)⟩

theorem divTrans (pq : divAt d p q) (qu : divAt d q u) : divAt d p u := by
  obtain ⟨a,pa,qa,ea,da⟩ := pq
  obtain ⟨b,qb,ub,eb,db⟩ := qu
  obtain ⟨w,aw,bw,ew,h⟩ := moveUp qa qb ea da db
  exact ⟨w,trans pa aw,trans ub bw,ew.trans eb,h⟩

theorem commonByPrefix (p1 : divAt d p t) (q1 : divAt d q t) : commonAt d p q := by
  obtain ⟨a,pa,ta,ea,da⟩ := p1
  obtain ⟨b,qb,tb,_,db⟩ := q1
  obtain ⟨w,aw,bw,_,h⟩ := moveUp ta tb ea da db
  exact ⟨w,trans pa aw,trans qb bw,h⟩

theorem bounded {j : P} (h : Join p q j) : commonAt d p q ↔ act j ≤ d := by
  constructor
  · rintro ⟨z,x,y,a⟩
    exact trans (active (h.least x y)) a
  · exact fun e => ⟨j,h.left,h.right,e⟩

/-- This is the poset of old lifts at d before quotienting representatives
by mutual division. The conclusion gives a single witness for all roots
where the two classes have a common continuation. -/
structure Answer (p q : P) (d : H) (j : P) (r : H) : Prop where
  least : Join p q j
  endpoint : Join (hor p) (hor q) (hor j)
  root : Join d (act j) r
  oldRoot : old d → old r
  whereSuccess : ∀ v, d ≤ v → ((∃ t, divAt v p t ∧ divAt v q t) ↔ r ≤ v)
  leastAt : ∀ v, r ≤ v → divAt v p j ∧ divAt v q j ∧
    ∀ t, divAt v p t → divAt v q t → divAt v j t

theorem solution {v : H} (dv : d ≤ v) (pt : divAt v p t) (qt : divAt v q t) :
    ∃ j r, Answer p q d j r := by
  have pc := commonByPrefix pt qt
  obtain ⟨j,h,k⟩ := intersection (let ⟨z,x,y,_⟩ := pc; ⟨z,x,y⟩)
  obtain ⟨r,f⟩ := Horizontal.join ⟨v,dv,(bounded h).mp pc⟩
  have ok : ∀ v, r ≤ v → divAt v p j ∧ divAt v q j := fun _ rv =>
    ⟨⟨j,h.left,Order.rfl,rfl,trans f.right rv⟩,⟨j,h.right,Order.rfl,rfl,trans f.right rv⟩⟩
  refine ⟨j,r,⟨h,k,f,fun e => Horizontal.oldJoin f e (OldSystem.original j),?_,?_⟩⟩
  · intro v' dv'
    constructor
    · rintro ⟨z,x,y⟩
      exact f.least dv' ((bounded h).mp (commonByPrefix x y))
    · exact fun e => ⟨j,ok v' e⟩
  · intro v' rv'
    refine ⟨(ok _ rv').1,(ok _ rv').2,?_⟩
    intro z x y
    obtain ⟨a,pa,za,ea,da⟩ := x
    obtain ⟨b,qb,zb,eb,db⟩ := y
    obtain ⟨g,ag,bg,eg,hg⟩ := moveUp za zb ea da db
    exact ⟨g,h.least (trans pa ag) (trans qb bg),trans zb bg,eg.trans eb,hg⟩

/-- Mutual division is exactly equality after restriction to one
old stage. It is the equivalence used in the direct limit. -/
theorem atStage : divAt d p q ∧ divAt d q p ↔
    ∃ z, p ≤ z ∧ q ≤ z ∧ hor z = hor p ∧ hor z = hor q ∧ act z ≤ d := by
  constructor
  · rintro ⟨xy,yx⟩
    have e := Order.antisymm (divAtIff.mp xy).1 (divAtIff.mp yx).1
    obtain ⟨z,x,y,k,h⟩ := xy
    exact ⟨z,x,y,k.trans e.symm,k,h⟩
  · rintro ⟨z,x,y,h,k,a⟩
    exact ⟨⟨z,x,y,k,a⟩,⟨z,y,x,h,a⟩⟩

/-- At the new horizontal letter m, every old root below m is caught
by a member of the path. An old division that holds at m must already
hold in the original total diagram at some finite level. -/
theorem reachesPath (path : Nat → P)
    (mono : ∀ {i j}, i ≤ j → path i ≤ path j)
    (full : ∀ r, old r → r ≤ d → ∃ i, r ≤ act (path i))
    {i : Nat} (h : divAt d p (path i)) : ∃ k, p ≤ path k := by
  obtain ⟨z,pz,iz,e,zd⟩ := h
  obtain ⟨j,hj⟩ := full _ (OldSystem.original z) zd
  have ik := mono (Nat.le_max_left i j)
  have jk := mono (Nat.le_max_right i j)
  exact ⟨max i j,trans pz (vertical iz ik e (trans hj (active jk)))⟩

open LiftedLetters Base Geometry
variable {X : Type 1} [Order X] [Base X] [Geometry X] {x y z : X}

/-- Read old arrows at the root d in terms of old positions.
Only reflection of division for the displayed representatives is used. -/
structure Reading (P : Type 1) {H : Type 1} [Horizontal H] [Data P H]
    (d : H) (x : X) where
  represents : ∀ {t : X}, O x t → P → Prop
  reflect : ∀ {a b : X} {f : O x a} {g : O x b} {p q},
    represents f p → represents g q → DivOld f g → divAt d p q

/-- The direct-limit test and the vertical comparison together give
the insertion test on the old system. Entry updates from the initial
generator are exactly the restricted members of the prescribed path. -/
theorem insertion (path : Nat → P)
    (mono : ∀ {i j}, i ≤ j → path i ≤ path j)
    (full : ∀ r, old r → r ≤ d → ∃ i, r ≤ act (path i))
    (view : Reading P d x) (f : O x y) (initial : Entry x z)
    (shown : view.represents f p)
    (sequence : ∀ (i : Node z) (a : follows initial.node i),
      ∃ n, view.represents (Base.mul initial.word (next a)) (path n))
    (hit : DivLetter f (Symbol.fresh (ofEntry initial))) :
    ∃ k, p ≤ path k := by
  obtain ⟨i,a,h⟩ := (stageTest f initial).mp hit
  obtain ⟨n,hn⟩ := sequence i a
  exact reachesPath path mono full (view.reflect shown hn h)

end OldStages
#print axioms OldStages.solution
#print axioms OldStages.atStage
#print axioms OldStages.insertion
