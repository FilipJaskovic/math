import FJ.SetTheory.PartitionPrinciple.Diagrams.Construction.Request
import FJ.SetTheory.PartitionPrinciple.Forcing.Cofinality
import FJ.SetTheory.PartitionPrinciple.Forcing.Matching

/-! The only long input to a copy request is a countable list. Convert
every vertex of the actual quotient problem to such a request. This also
checks the special request with the identity as its anchor. -/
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
open DiagramStage (Request)
namespace Final

structure Markers (D : Request P T) (K : Type 1) where
  atPos : K → P
  active : D.horizontal = false → ∀ i, root (atPos i) = endpt (atPos i)
  horizontal : D.horizontal = true → ∀ i, root (atPos i) = endpt D.stop
  accepts : ∀ i, fits (atPos i) D.beta
  aligns : ∀ i, atPos i * D.beta = D.stop
  includes : ∀ n i, D.row n ≤ atPos i
  profile : ∀ f, f ≤ D.alpha → (∀ n, ¬f ≤ D.row n) →
    ∀ i j, Join f (atPos i) j → root j = root D.stop
  exactEnd : D.horizontal = true → ∀ f, f ≤ D.alpha → (∀ n, ¬f ≤ D.row n) →
    ∀ i j, Join f (atPos i) j → endpt j = endpt D.stop
  different : ∀ i l, i ≠ l → Join (atPos i) (atPos l) D.stop

/-- This is the supply required at the union of the stages. -/
def Rich (E : P) (K : Type 1) := ∀ D : Request P T, D.ret = E → Nonempty (Markers D K)

namespace Markers
variable {D : Request P T} (H : Markers D K)

theorem activeSource (h : D.horizontal = false) (i : K) : source (H.atPos i) = 1 := by
  apply Monoid.cancel (x := endpt (H.atPos i))
  rw [System.sourceEq,Monoid.mulOne,H.active h]

theorem horizontalSource (h : D.horizontal = true) (i : K) :
    source (H.atPos i) = endpt D.beta := by
  apply Monoid.cancel (x := endpt (H.atPos i))
  rw [System.sourceEq,H.horizontal h i,← H.aligns i,System.mulEnd (H.accepts i)]

end Markers

variable {v : Vertex (Above q)}

/-- The witness has been vertically restricted in the horizontal case. -/
structure Input (v : Vertex (Above q)) (p t : Tile P T I kind) (α β E : P) : Prop where
  pFull : p.Full
  qFull : q.Full
  base : p.Along q E
  proper : endpt E ≠ 1
  anchor : q.Along v.root.val α
  exampleAt : p.Along t β
  new : endpt β ≠ 1
  low : Flat v → t.level = endpt β
  high : ¬Flat v → t.Full

namespace Input
variable (A : Input v p t α β E) (s : Listing v)

def data : Request P T := by
  classical
  exact {
    alpha := α
    beta := β
    ret := E
    fullA := Tile.fromFull A.qFull A.anchor
    fullB := Tile.fromFull A.pFull A.exampleAt
    fullE := Tile.fromFull A.pFull A.base
    b := A.new
    e := A.proper
    row := s.atStep
    first := s.first
    under := fun i => (s.ok i).under A.anchor
    mono := fun h => s.up _ _ h
    horizontal := decide (Flat v)
    reached := fun h => (s.flat A.qFull A.anchor).mp (of_decide_eq_true h) }

theorem horizontal : (A.data s).horizontal = true ↔ Flat v := by
  classical
  exact decide_eq_true_iff

theorem slot (H : Markers (A.data s) K) (i : K) : source (H.atPos i) = t.level := by
  by_cases h : Flat v
  · exact (H.horizontalSource ((A.horizontal s).mpr h) i).trans (A.low h).symm
  have w : (A.data s).horizontal = false :=
    Bool.eq_false_iff.mpr (fun e => h ((A.horizontal s).mp e))
  exact (H.activeSource w i).trans (A.high h).symm

theorem omitted {f : P} (h : v.root.val.level ≤ root f) (e : ¬Uses v f) :
    ∀ n, ¬ f ≤ s.atStep n :=
  fun n b => e ((s.ok n).down b h)

def copies (H : Markers (A.data s) K) : Repetitions v p t α β E K where
  base := A.base
  anchor := A.anchor
  witness := A.exampleAt
  marker := H.atPos
  reach i := trans (leOfEq s.level.symm) (System.active (H.includes 0 i))
  domain := A.slot s H
  common := H.aligns
  inside := by
    intro f h i
    obtain ⟨n,l⟩ := s.covers h
    exact trans l (H.includes n i)
  stop h k n i j := H.profile _ k (omitted s h n) i _ j
  strong e _ _ h k n i j := H.exactEnd ((A.horizontal s).mpr e) _ k (omitted s h n) i _ j
  apart := H.different

include A in
theorem repetitions (M : Gauge T) (h : Rich E K) : Nonempty (Repetitions v p t α β E K) := by
  obtain ⟨l⟩ := listing M v
  obtain ⟨c⟩ := h (A.data l) rfl
  exact ⟨A.copies l c⟩

end Input

/-- Special case for repeatedly copying a placement across the common base. -/
theorem overBase (h : Rich E K) (r : root E = endpt E) (e : endpt E ≠ 1)
    (c : root β = endpt β) (b : endpt β ≠ 1) :
    ∃ m : K → P, (∀ i, source (m i) = 1 ∧ m i * β = E) ∧
      ∀ i j, i ≠ j → Join (m i) (m j) E := by
  let D : Request P T := {
    alpha := System.identity
    beta := β
    ret := E
    fullA := System.base.trans System.top.symm
    fullB := c
    fullE := r
    b := b
    e := e
    row := fun _ => System.identity
    first := System.top
    under := fun _ => Order.rfl
    mono := fun _ => Order.rfl
    horizontal := false
    reached := by intro h; contradiction }
  obtain ⟨H⟩ := h D rfl
  have l : D.stop = E := System.unit _
  exact ⟨H.atPos, fun i => ⟨H.activeSource rfl i, (H.aligns i).trans l⟩,
    fun i j z => l ▸ H.different i j z⟩


/-- Work with one full extension carrying the chosen new label. At a
horizontal vertex use just its window. The window retains every parent
and every child whose parent already belonged to p. -/
theorem prepare {j : I} (hp : p.Full) (hq : q.Full) (ht : t.Full) (base : p.Along q E)
    (e : endpt E ≠ 1) (a : q.Along v.root.val α) (k : p ≤ t)
    (u : t.contains j) (w : ¬p.contains j)
    (low : Flat v → kind j = true ∨ ∃ i, t.Edge j i ∧ p.contains i) :
    ∃ s β, Input v p s α β E ∧ s ≤ t ∧ s.contains j ∧ (¬Flat v → s = t) := by
  obtain ⟨γ,r⟩ := k
  have n : endpt γ ≠ 1 := by
    intro l
    have z : root γ = t.level := (Tile.fromFull hp r).trans (l.trans ht.symm)
    exact w ((r.sameSource (t.unitAlong l z)).symm ▸ u)
  by_cases f : Flat v
  · obtain ⟨s,d,g,y,h,o⟩ := Tile.existsWindowAt hp r
    obtain ⟨β,b⟩ := d.over
    have r' : γ = β := (r.exclusive (y.through b)).trans
      (System.leftUnit h (System.fitsIff.mpr (y.fromLevel.symm ▸ b.into)))
    subst γ
    refine ⟨s,β,⟨hp,hq,base,e,a,b,n,?_,fun m => False.elim (m f)⟩,d.under,?_,
      fun m => False.elim (m f)⟩
    · exact fun _ => y.fromLevel.symm.trans (Tile.verticalSource h o)
    rcases low f with p|⟨i,c,l⟩
    · exact d.parents p u
    exact (d.children c).mpr l
  exact ⟨t,γ,⟨hp,hq,base,e,a,r,n,fun l => False.elim (f l),fun _ => ht⟩,
    Order.rfl,u,fun _ => rfl⟩

end Final
end
end DiagramForcing

#print axioms DiagramForcing.Final.Input.repetitions
#print axioms DiagramForcing.Final.overBase
#print axioms DiagramForcing.Final.prepare
