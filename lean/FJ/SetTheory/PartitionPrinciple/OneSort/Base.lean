import FJ.SetTheory.PartitionPrinciple.OneSort.Amalgamation
import FJ.SetTheory.PartitionPrinciple.Forcing.Ground.GroundConstruction

/-! Requirements on the one-sort system and the supply of disjoint places. -/
namespace DiagramStage
open LiftedProbe HorizontalProbe HorizontalWords
open Order (trans)
open DiagramStage.System (endpt root fits source)
noncomputable section
namespace Construction.Plain
open DiagramForcing
variable {M N : Type 1} [Index M] [Capacity M]


structure OneSort (A : Stage M) : Prop where
  basic : Simple A.P
  pair : PlainBuilds A.P A.T Two
  triple : PlainBuilds A.P A.T (Option Two)
  markers : ∀ D : Request A.P A.T, Saturated D → Nonempty (Final.Markers D M)

omit [Capacity M] in
theorem Line.holes (d : Line M) : Nonempty (Holes d.A.E M) := by
  let D : Request d.A.P d.A.T := {
    alpha := System.identity
    beta := d.A.E
    ret := d.A.E
    fullA := System.base.trans System.top.symm
    fullB := d.A.full
    fullE := d.A.full
    b := d.A.proper
    e := d.A.proper
    row := fun _ => System.identity
    first := System.top
    under := fun _ => Order.rfl
    mono := fun _ => Order.rfl
    horizontal := false
    reached := by intro h; contradiction }
  obtain ⟨H⟩ := d.markers D fun _ i =>
    ⟨i,leOfEq (System.base.trans System.top.symm)⟩
  have l : D.stop = d.A.E := System.unit _
  exact Tower.holesFrom d.A.proper H.atPos
    (fun i => ⟨H.activeSource rfl i, (H.aligns i).trans l⟩)
    fun i j z => l ▸ H.different i j z

def complete (o : Calendar M) : Complete M OneSort :=
  let v := line o
  ⟨v.A,v.gauge,v.history,Classical.choice v.holes,⟨v.basic,v.pair,v.triple,v.markers⟩⟩

def setupPlain (o : Calendar M) (a : Larger M N) : Setup M N OneSort :=
  ⟨complete o,o,a⟩

end Construction.Plain
end
end DiagramStage
