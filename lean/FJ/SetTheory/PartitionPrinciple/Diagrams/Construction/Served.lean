import FJ.SetTheory.PartitionPrinciple.Diagrams.Construction.LongRun

/-! Convert the run to the two scheduling hypotheses for the
tower. In particular the `Slot.fresh` assertion holds against every
earlier carried marker at the actual time of insertion. -/
namespace DiagramStage
open LiftedProbe HorizontalProbe HorizontalWords
open Order (trans)
open DiagramStage.System (endpt root fits)
noncomputable section

namespace Construction
open HorizontalSuffix
variable {I : Type 1} [Index I] [Capacity I] {i j k : I}
variable {o : Calendar I} {X : I → Memo I}

namespace Successful
variable {P : Policy I} (r : Successful P o X)


def layers (r : Successful P o X) : Layers (fun i => (X i).obj) where
  go := fun {_ j} p => (r j).map p
  fixed i := (r i).atSelf
  compose := fun {_ j k} p q => (r k).through (r j) p q

abbrev D := r.layers.tower
abbrev result := r.layers.finish (Size.same I)

theorem logged (k : I) : (r.layers.go (o.grows k).1).Logged :=
  (r _).logged _ (o.grows k) rfl _ ((r _).value (o.grows k).1)

theorem performAt {k : I} (a : i ≤ k) (t : Task (X i).obj) (n : I)
    (e : o.stamp i t n = k) :
    P.accepts (Task.move (r.layers.go a) t) →
    Task.run (r.layers.go (o.grows k).1) (Task.move (r.layers.go a) t) :=
  (r _).performed k (o.grows k) rfl _ ((r _).value (o.grows k).1) i a _ ((r k).value a) t n e

variable (r : Successful (bothSorts I) o X)

theorem paid {k : I} (a : i ≤ k) (t : Task (X i).obj) (n : I)
    (e : o.stamp i t n = k) :
    Task.run (r.layers.go (o.grows k).1) (Task.move (r.layers.go a) t) :=
  r.performAt a t n e trivial

theorem pairs : r.D.Meets DiagramForcing.Two := by
  intro i C
  let t : Task (X i).obj := .inr (.inl C)
  let k := o.stamp i t Index.first
  have a := o.ready i t Index.first
  exact ⟨k,a,fun h => ⟨o.succ k,(o.grows k).1,r.paid a t Index.first rfl h⟩⟩

theorem triples : r.D.Meets (Option DiagramForcing.Two) := by
  intro i C
  let t : Task (X i).obj := .inr (.inr (.inl C))
  let k := o.stamp i t Index.first
  have a := o.ready i t Index.first
  exact ⟨k,a,fun h => ⟨o.succ k,(o.grows k).1,r.paid a t Index.first rfl h⟩⟩

theorem finite (n : Nat) : r.D.Meets (DiagramForcing.FiniteLabel n) := by
  intro i C
  let t : Task (X i).obj := .inr (.inr (.inr ⟨n,C⟩))
  have a := o.ready i t Index.first
  exact ⟨_,a,fun h => ⟨_,(o.grows _).1,r.paid a t Index.first rfl h⟩⟩

theorem all (n : Nat) : DiagramForcing.Builds r.result.P r.result.T (DiagramForcing.FiniteLabel n) := by
  refine r.D.builds ?_ (r.finite n)
  intro f
  let u : Nat → I := fun i => if h : i < n then f ⟨⟨i,h⟩⟩ else Index.first
  obtain ⟨i,p⟩ := o.long u
  exact ⟨i,fun j => by simpa only [u,dif_pos j.down.isLt] using p j.down.val⟩

variable (B : Request (r.D.P i) (r.D.T i))

def slot (n : I) : r.D.Slot B := by
  let t : Task (X i).obj := .inl B
  let k := o.stamp i t n
  have a := o.ready i t n
  have b := (o.grows k).1
  have h : ∃ m, ((r.D.next (trans a b)).send B).Carried m ∧
      ∀ w, ((r.D.next a).send B).Carried w →
        Join m ((r.D.next b).high.run w) ((r.D.next (trans a b)).send B).stop :=
    by rw [r.D.chain a b]; exact r.paid a t n rfl
  have u := Classical.choose_spec h
  exact ⟨k,o.succ k,a,b,Classical.choose h,u.1,u.2⟩

def agenda : r.D.Scheduled I B where
  time := r.slot B
  distinct := by
    intro a b h
    let t : Task (X i).obj := .inl B
    exact o.separated (i:=o.stamp i t a) (j:=o.stamp i t b) (fun e => h (o.unique e).2)

theorem supply :
    DiagramForcing.Builds r.result.P r.result.T DiagramForcing.Two ∧
    DiagramForcing.Builds r.result.P r.result.T (Option DiagramForcing.Two) ∧
    DiagramForcing.Final.Rich r.result.E I ∧ Nonempty (DiagramForcing.Holes r.result.E I) := by
  obtain ⟨u,v⟩ := r.D.both r.pairs r.triples
  have h : DiagramForcing.Final.Rich r.result.E I :=
    Tower.rich (D:=r.D) r.layers.continuous o.long (fun _ C _ => ⟨r.agenda C⟩)
  exact ⟨u,v,h,Tower.holes r.result.full r.result.proper h⟩

end Successful
end Construction
end
end DiagramStage

#print axioms DiagramStage.Construction.Successful.agenda
#print axioms DiagramStage.Construction.Successful.supply
