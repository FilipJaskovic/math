import FJ.SetTheory.PartitionPrinciple.Diagrams.Construction.Carried
import FJ.SetTheory.PartitionPrinciple.Forcing.TileGround

/-!
The data of a finite merger, before testing validity. For generality
a parent overlap need not be accompanied by a child overlap. In the
application to batches they always occur together.
-/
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

structure Pattern (L P T : Type 1) where
  start : L → T
  meet : L → L → Prop
  first : L → L → T
  second : L → L → T
  joint : L → L → Prop
  left : L → L → P
  right : L → L → P

namespace Pattern

def send (B : Pattern L P T) (u : Pass P Q) : Pattern L Q U where
  start i := u.low.run (B.start i)
  meet := B.meet
  first i j := u.low.run (B.first i j)
  second i j := u.low.run (B.second i j)
  joint := B.joint
  left i j := u.high.run (B.left i j)
  right i j := u.high.run (B.right i j)

variable {B : Pattern L P T} {A : Attachment L P T} {i j : L}

structure Fits (B : Pattern L P T) (A : Attachment L P T) : Prop where
  level : ∀ i, A.start i = B.start i
  parents : ∀ i j u v, A.parent.eqv.r (i,u) (j,v) ↔ B.meet i j ∧
    ∃ w, u = B.first i j * w ∧ v = B.second i j * w
  on : ∀ i j, B.joint i j → ∃ c : Joint A.parent A.start A.rel i j,
    c.l = B.left i j ∧ c.r = B.right i j
  all : ∀ {x y}, A.rel.r x y → B.joint x.index y.index

def Valid (B : Pattern L P T) := ∃ A, B.Fits A

theorem coded (A : Attachment L P T) : ∃ B : Pattern L P T, B.Fits A := by
  let meet := fun i j => ∃ x y, A.parent.eqv.r (i,x) (j,y)
  let linked := fun i j => Nonempty (Joint A.parent A.start A.rel i j)
  have p (i j : L) : ∃ a : T × T, ∀ u v, A.parent.eqv.r (i,u) (j,v) ↔ meet i j ∧
      ∃ w, u = a.1*w ∧ v = a.2*w := by
    by_cases h : meet i j
    · obtain ⟨x,y,l⟩ := h
      obtain ⟨a,b,t⟩ := A.parent.meet l
      exact ⟨(a,b),fun u v => ⟨fun k => ⟨⟨x,y,l⟩,(t _ _).mp k⟩,fun k => (t _ _).mpr k.2⟩⟩
    exact ⟨(1,1),fun u v => ⟨fun k => False.elim (h ⟨u,v,k⟩),fun k => False.elim (h k.1)⟩⟩
  have q (i j : L) : ∃ a : P × P, linked i j →
      ∃ c : Joint A.parent A.start A.rel i j, c.l = a.1 ∧ c.r = a.2 := by
    by_cases h : linked i j
    · obtain ⟨c⟩ := h
      exact ⟨(c.l,c.r),fun _ => ⟨c,rfl,rfl⟩⟩
    exact ⟨(System.identity,System.identity),fun z => False.elim (h z)⟩
  exact ⟨⟨A.start,meet,fun i j => (p i j).choose.1,fun i j => (p i j).choose.2,
    linked,fun i j => (q i j).choose.1,fun i j => (q i j).choose.2⟩,
    fun _ => rfl,fun i j => (p i j).choose_spec,fun i j => (q i j).choose_spec,
    fun h => A.meet h⟩


theorem earlier (c d : Joint A.parent A.start A.rel i j) : c.l ≤ d.l ∧ c.r ≤ d.r := by
  obtain ⟨w,k,b,e⟩ := (c.leaves _ _).mp d.eqv
  exact ⟨trans (System.extend k) (leOfEq b.symm),
    trans (System.extend (c.sameFits.mp k)) (leOfEq e.symm)⟩

theorem Fits.identify (h : B.Fits A) (c : Joint A.parent A.start A.rel i j) :
    B.joint i j ∧ c.l = B.left i j ∧ c.r = B.right i j := by
  have e := h.all c.eqv
  obtain ⟨d,k,t⟩ := h.on i j e
  have a := earlier (A := A) c d
  have b := earlier (A := A) d c
  exact ⟨e,(Order.antisymm a.1 b.1).trans k,(Order.antisymm a.2 b.2).trans t⟩

structure Solution (B : Pattern L P T) where
  embed : L → P
  domain : ∀ i, source (embed i) = B.start i
  comp : ∀ i j, B.joint i j →
    fits (embed i) (B.left i j) ∧ fits (embed j) (B.right i j)
  joint : ∀ i j, B.joint i j → embed i * B.left i j = embed j * B.right i j
  meet : ∀ i j, B.joint i j →
    Join (embed i) (embed j) (embed i * B.left i j) ∧
    Join (endpt (embed i)) (endpt (embed j)) (endpt (embed i * B.left i j))
  disjoint : ∀ i j, ¬ B.meet i j → ¬Compatible (endpt (embed i)) (endpt (embed j))

def Solution.frame (s : B.Solution) (h : B.Fits A) : Frame A where
  embed := s.embed
  domain i := (s.domain i).trans (h.level i).symm
  joint c := by
    obtain ⟨k,a,b⟩ := h.identify c
    rw [a,b]
    exact s.joint _ _ k
  meet c := by
    obtain ⟨k,a,_⟩ := h.identify c
    rw [a]
    exact s.meet _ _ k
  disjoint := by
    intro i j e
    apply s.disjoint
    intro p
    exact e _ _ (A.parent.equal.mpr ((h.parents _ _ _ _).mpr
      ⟨p,1,(Monoid.mulOne _).symm,(Monoid.mulOne _).symm⟩))

def Solution.send (s : B.Solution) (u : Pass P Q) : (B.send u).Solution where
  embed i := u.high.run (s.embed i)
  domain i := u.number.trans (congrArg u.low.run (s.domain i))
  comp i j k := ⟨u.allowed.mpr (s.comp _ _ k).1,u.allowed.mpr (s.comp _ _ k).2⟩
  joint i j k := (u.prod (s.comp _ _ k).1).symm.trans
    ((congrArg u.high.run (s.joint _ _ k)).trans (u.prod (s.comp _ _ k).2))
  meet i j k := by
    obtain ⟨a,b⟩ := s.meet i j k
    have c := u.high.keep a
    have d := u.low.keep b
    rw [← u.upper,← u.upper,← u.upper,u.prod (s.comp _ _ k).1] at d
    rw [u.prod (s.comp _ _ k).1] at c
    exact ⟨c,d⟩
  disjoint i j k := by rw [u.upper,u.upper]; exact u.low.no (s.disjoint _ _ k)


variable [Joins T]
def Fits.create (h : B.Fits A) : (B.send A.out).Solution where
  embed := A.center
  domain i := (A.centerSource i).trans (congrArg A.out.low.run (h.level i))
  comp := by
    intro i j k
    obtain ⟨c,a,b⟩ := h.on i j k
    change fits _ (A.keep (B.left i j)) ∧ fits _ (A.keep (B.right i j))
    rw [←a,←b]
    exact ⟨A.canAct c.li,A.canAct c.rj⟩
  joint := by
    intro i j k
    obtain ⟨c,a,b⟩ := h.on i j k
    change A.center i * A.keep (B.left i j) = A.center j * A.keep (B.right i j)
    rw [←a,←b]; exact A.meetAt c
  meet := by
    intro i j k
    obtain ⟨c,a,_⟩ := h.on i j k
    have t := A.both c
    rw [a] at t
    exact t
  disjoint i j k := by
    exact (A.disjoint (i := i) (j := j)
      (fun x y e => k (((h.parents i j x y).mp (A.parent.equal.mp e)).1))).1

end Pattern
end
end DiagramStage

#print axioms DiagramStage.Pattern.coded
#print axioms DiagramStage.Pattern.Solution.frame
#print axioms DiagramStage.Pattern.Fits.create
#print axioms DiagramStage.Pattern.Solution.send
