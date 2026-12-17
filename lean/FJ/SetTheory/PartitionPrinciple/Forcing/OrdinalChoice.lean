import FJ.SetTheory.PartitionPrinciple.Forcing.Requests
import FJ.SetTheory.PartitionPrinciple.Forcing.Names.SingleLabels

/-!
An alternative proof of the choice step, entirely with ground conditions.
For each member of the family, project a dense set of witnesses to the
same fixed placement q. The translated witness must be compatible with
the binary decisions already taken, even away from the base.
-/
namespace DiagramForcing
open LiftedProbe (Order)
open LiftedProbe.Order (trans)
open DiagramSelection LocalClasses
noncomputable section

variable {D I G κ : Type 1} [Order D] [Group G] [Action G I] [Action G D] [OrderedAction G D]
variable {J : Ground D I G} {q : D} {g : G} {F F' : I → κ → Bool}

namespace Ground
variable {H Ω M V A : Type 1} {full : D → Prop} [Group H] [Action H Ω] [Action H I]
  [Action H (Above q)] [OrderedAction H (Above q)]

def Repeats (J : Ground D I G) (K : Type 1) (p q : D) (full : D → Prop) :=
  ∀ t, full t → p ≤ t → p ≠ t → ∃ c : Copies J K p t, ∀ x, c.perm x • t ≤ q

theorem Copies.repeatWithin {p : D} {K : Type 1} (m : Marked J κ)
    (c : Copies J K p m.dia) (large : DiagramForcing.Ample κ K)
    (h : ∀ x, c.perm x • m.dia ≤ q) (u : q ≤ m.dia) :
    ∃ x, ∃ n, m ≤ n ∧ c.perm x • m ≤ n := by
  obtain ⟨d,e,x,g⟩ := c.dense large m.bits (fun _ _ _ a => a.2)
  have a : m.Agree (c.perm x • m) := fun b l => d.clear (e _ _ _ b) (g _ _ _ l)
  exact ⟨x,_,Marked.mergeBoth (p := m) (q := c.perm x • m) Order.rfl (Order.trans (h x) u) a⟩

def Hit (J : Ground D I G) (q : D) (X : Table J κ) (m : Marked J κ) :=
  ∃ i, J.has q i ∧ (X i).holds m

theorem uniformMeet {K : Type 1} {p : D} {s : Marked J κ} {X : Table J κ}
    (wide : Wide J κ full) (large : DiagramForcing.Ample κ K)
    (root : p ≤ q) (copies : Repeats J K p q full) (a : q ≤ s.dia)
    (supp : Supports p X) (inhabited : DenseHere s (fun t => ∃ i, (X i).holds t)) :
    DenseHere s (Hit J q X) := by
  intro u hu
  obtain ⟨v,k,i,b⟩ := inhabited _ hu
  obtain ⟨t,l,f,_,j⟩ := wide.cover v (fun _ _ _ z => z) (some i)
  have e := trans k l
  have d := trans a (trans hu e).dia
  have z := j i rfl
  have w := (X i).stronger l b
  by_cases atBase : J.has p i
  · exact ⟨t,e,i,J.mono root atBase,w⟩
  have diff : p ≠ t.dia := fun h => atBase (h.symm ▸ z)
  obtain ⟨c,h⟩ := copies _ f (trans root d) diff
  obtain ⟨x,n,g,m⟩ := c.repeatWithin t large h d
  have w' := (sent (c.perm x) X t i).mpr w
  rw [supp _ (c.fixed x)] at w'
  exact ⟨n,trans e g,_,J.mono (h x) ((J.moved _ _ _).mpr z),(X _).stronger m w'⟩

end Ground
end
end DiagramForcing


namespace DiagramForcing
open LiftedProbe (Order Join leOfEq)
open LiftedProbe.Order (trans)
open HorizontalProbe (Monoid)
open DiagramStage (System)
open DiagramStage.System (endpt root source fits)
open DiagramSelection
noncomputable section

variable {T P G I : Type 1} [Monoid T] [Order P] [Mul P] [System P T]
open LocalClasses
open Ground (Above)
open Point
variable {kind : I → Bool} {q p t : Tile P T I kind} {K L κ : Type 1} {α β E : P}
variable [Group G] [Action G I] [Colored G kind]
  {room : Fillable P T kind} {two : Builds P T DiagramForcing.Two}
  {three : Builds P T (Option DiagramForcing.Two)} {supply : Tile.Room P T G kind}

theorem Final.repeats (hp : p.Full) (hq : q.Full) (a : p.Along q E)
    (h : Rich E K) (e : endpt E ≠ 1) :
    Ground.Repeats (Tile.ground room two three supply) K p q Tile.Full := by
  rintro t ht ⟨β,b⟩ neq
  have ne : endpt β ≠ 1 := by
    intro l
    have u : root β = t.level := (Tile.fromFull hp b).trans (l.trans ht.symm)
    exact neq (b.sameSource (t.unitAlong l u))
  obtain ⟨m,f,k⟩ := overBase h (Tile.fromFull hp a) e (Tile.fromFull hp b) ne
  have r (i : K) : q.level ≤ root (m i) := by
    rw [hq]; exact HorizontalProbe.initial _
  let s (i : K) := q.sub (r i)
  have u (i) : (s i).Along q (m i) := q.subAlong _
  have v (i) : (s i).level = t.level := (f i).1.trans ht.symm
  have onBase (i) : p.Along (s i) β := by
    have d : (s i).level ≤ root β := by rw [v]; exact b.into
    have j := (s i).subAlong d
    have l := (u i).through j
    rw [(f i).2] at l
    rwa [← l.sameSource a]
  have move (i) := Tile.anchored supply b (onBase i) (v i).symm
  let g := fun i => Classical.choose (move i)
  have done (i) : g i • t = s i := (Classical.choose_spec (move i)).1
  refine ⟨⟨g,b.below,fun i => (Classical.choose_spec (move i)).2,?_⟩,?_⟩
  · intro i j z
    rw [done,done]
    intro l c d
    obtain ⟨x,y⟩ := (u i).mono c
    obtain ⟨_,m0,z0⟩ := System.joins ⟨_,(k i j z).left,(k i j z).right⟩
    rw [m0.unique (k i j z)] at z0
    exact (a.onImage y).mpr (Point.least (k i j z) z0
      (((u i).onImage y).mp c) (((u j).onImage y).mp d))
  · intro i
    change g i • t ≤ q
    rw [done]; exact (u i).below

end
end DiagramForcing

#print axioms DiagramForcing.Final.repeats
#print axioms DiagramForcing.Ground.uniformMeet
