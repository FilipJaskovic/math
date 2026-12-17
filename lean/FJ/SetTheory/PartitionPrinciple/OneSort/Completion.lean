import FJ.SetTheory.PartitionPrinciple.OneSort.Service

/-! The one-sort recursion supplies arbitrarily many copies for saturated
requests and all mergers of full monochrome diagrams. -/
namespace DiagramStage
open LiftedProbe HorizontalProbe HorizontalWords
open Order (trans)
open DiagramStage.System (endpt root fits source)
noncomputable section
namespace Construction.Plain
open DiagramForcing (Two Frame)
variable {I : Type 1} [Index I] [Capacity I] {i : I}
variable {o : Calendar I} {X : I → Memo I}


def PlainBuilds (P T L : Type 1) [Monoid T] [Order P] [Mul P] [System P T] :=
  ∀ (A : Attachment L P T), (∀ i, A.start i = 1) →
    (∀ {i j}, ∀ c : Joint A.parent A.start A.rel i j, root c.l = endpt c.l) →
    Nonempty (Frame A)

theorem build {T P L : Type 1} [Monoid T] [Order P] [Mul P] [System P T]
    (h : ∀ B : Pattern L P T, Clean B → B.Valid → Nonempty B.Solution) :
    PlainBuilds P T L := by
  intro A z e
  obtain ⟨B,f⟩ := Pattern.coded A
  have c : Clean B := by
    refine ⟨fun i => (f.level i).symm.trans (z i),?_⟩
    intro i j l
    obtain ⟨q,u,_⟩ := f.on i j l
    rw [←u];exact e q
  obtain ⟨s⟩ := h B c ⟨A,f⟩
  exact ⟨s.frame f⟩

theorem cleanReflect {P T Q U L : Type 1} [Monoid T] [Order P] [Mul P] [System P T]
    [Monoid U] [Order Q] [Mul Q] [System Q U] {B : Pattern L P T} (a : Pass P Q)
    (h : Clean (B.send a)) : Clean B := by
  constructor
  · exact fun i => a.low.inj ((h.1 i).trans a.unit.symm)
  intro i j k
  exact a.low.inj ((a.active _).symm.trans ((h.2 i j k).trans (a.upper _)))

omit [Capacity I] in
theorem atTower {L : Type 1} (d : Tower I) (z : Bounded I L)
    (h : ∀ i, ∀ C : Pattern L (d.P i) (d.T i), Clean C → ∃ (j : I) (a : i ≤ j),
      (C.send (d.next a)).Valid →
      ∃ (k : I) (b : j ≤ k), Nonempty (((C.send (d.next a)).send (d.next b)).Solution)) :
    PlainBuilds d.A d.H L := by
  apply build
  intro B v f
  obtain ⟨i,C,rfl⟩ := d.pattern z B
  obtain ⟨j,a,g⟩ := h i C (cleanReflect (d.inclusion i) v)
  rw [d.factor a] at f ⊢
  obtain ⟨k,b,⟨u⟩⟩ := g (Pattern.reflect (u:=d.inclusion j) (B:=C.send (d.next a)) f)
  rw [d.factor b]
  exact ⟨u.send (d.inclusion k)⟩

variable (r : Successful (policy I) o X)

theorem two : PlainBuilds r.result.P r.result.T Two := by
  apply atTower r.D DiagramStage.two
  intro i C c
  let t : Task (X i).obj := .inr (.inl C)
  have a := o.ready i t Index.first
  exact ⟨_,a,fun h => ⟨_,(o.grows _).1,
    r.performAt a t Index.first rfl (cleanSend C (r.D.next a) c) h⟩⟩

theorem three : PlainBuilds r.result.P r.result.T (Option Two) := by
  apply atTower r.D (plusOne DiagramStage.two)
  intro i C c
  let t : Task (X i).obj := .inr (.inr (.inl C))
  have a := o.ready i t Index.first
  exact ⟨_,a,fun h => ⟨_,(o.grows _).1,
    r.performAt a t Index.first rfl (cleanSend C (r.D.next a) c) h⟩⟩

variable (B : Request (r.D.P i) (r.D.T i))

def slot (z : Saturated B) (n : I) : r.D.Slot B := by
  let t : Task (X i).obj := .inl B
  let k := o.stamp i t n
  have a := o.ready i t n
  have b := (o.grows k).1
  have h : ∃ m, ((r.D.next (trans a b)).send B).Carried m ∧
      ∀ w, ((r.D.next a).send B).Carried w →
        Join m ((r.D.next b).high.run w) ((r.D.next (trans a b)).send B).stop :=
    by rw [r.D.chain a b]; exact r.performAt a t n rfl (z.send (r.D.next a))
  have u := Classical.choose_spec h
  exact ⟨k,o.succ k,a,b,Classical.choose h,u.1,u.2⟩

def agenda (z : Saturated B) : r.D.Scheduled I B where
  time := slot r B z
  distinct := by
    intro a b h
    let t : Task (X i).obj := .inl B
    exact o.separated (i:=o.stamp i t a) (j:=o.stamp i t b) (fun e => h (o.unique e).2)

theorem rich (d : Request r.result.P r.result.T) (z : Saturated d) :
    Nonempty (DiagramForcing.Final.Markers d I) := by
  obtain ⟨i,B,rfl⟩ := r.D.capture o.long d
  have s : Saturated B := by
    intro h i
    obtain ⟨j,k⟩ := z h i
    exact ⟨j,(r.D.inclusion _).low.cmp.mp (by rw [←Pass.active,←Pass.upper]; exact k)⟩
  exact (agenda r B s).markers r.layers.continuous

structure Line (I : Type 1) [Index I] where
  A : Stage I
  basic : Simple A.P
  gauge : DiagramForcing.Gauge A.T
  history : HorizontalSuffix.History I A.T
  pair : PlainBuilds A.P A.T Two
  triple : PlainBuilds A.P A.T (Option Two)
  markers : ∀ D : Request A.P A.T, Saturated D →
    Nonempty (DiagramForcing.Final.Markers D I)

def line (o : Calendar I) : Line I :=
  let y := constructWith (policy I) o
  ⟨y.result,atLimit y.D (fun i => (y i).valid),Heights.Sound.gauge y.result.valid,
    y.history,two y,three y,rich y⟩

end Construction.Plain
end
end DiagramStage
