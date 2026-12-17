import FJ.SetTheory.PartitionPrinciple.Diagrams.Construction.AtLimit
import FJ.SetTheory.PartitionPrinciple.Forcing.Requests

/-! From a list of individual insertions to all copies in the final
diagram. The times may be interleaved with unrelated operations. -/
namespace DiagramStage
open LiftedProbe HorizontalProbe HorizontalWords
open Order (trans)
open DiagramStage.System (endpt root fits)
noncomputable section


variable {I : Type 1} [Index I] {i j k : I}
namespace Tower
variable (D : Tower I)

open DiagramForcing.Final
variable {K : Type 1}

def Continuous := ∀ {i j} (a : i ≤ j), (D.next a).Preserves

/-- At each scheduled insertion the conclusion of Request.repeatable
is required over the old part. No pair of markers in the final system is
assumed to be separated. -/
structure Slot {i : I} (B : Request (D.P i) (D.T i)) where
  before : I
  after : I
  since : i ≤ before
  step : before ≤ after
  m : D.P after
  ok : ((D.next (trans since step)).send B).Carried m
  fresh : ∀ w, ((D.next since).send B).Carried w →
    Join m ((D.next step).high.run w) ((D.next (trans since step)).send B).stop

variable {D} {B : Request (D.P i) (D.T i)}
namespace Slot

variable (c : D.Continuous) (s t : D.Slot B)

def marker := D.put s.after s.m

include c in
theorem good : ((D.inclusion i).send B).Carried s.marker := by
  rw [D.factor (trans s.since s.step)]
  exact D.carried _ (fun p => c p) s.ok

include c in
theorem apart (p : t.after ≤ s.before) :
    Join s.marker t.marker ((D.inclusion i).send B).stop := by
  have eq : D.next s.since =
      (D.next (trans t.since t.step)).onward (D.next p) :=
    Pass.ext (fun _ => (D.chainLow _ _ _).symm) (fun _ => (D.chainHigh _ _ _).symm)
  have e : ((D.next s.since).send B).Carried ((D.next p).high.run t.m) := by
    rw [eq]
    exact c p t.ok
  have j := (D.inclusion s.after).high.keep (s.fresh _ e)
  have k : ((D.inclusion i).send B).stop =
      D.put s.after ((D.next (trans s.since s.step)).send B).stop := by
    rw [D.factor (trans s.since s.step)]
    exact (D.inclusion s.after).stop ((D.next (trans s.since s.step)).send B)
  have h : D.put s.after ((D.next s.step).high.run ((D.next p).high.run t.m)) = t.marker :=
    (D.highMap s.step _).trans (D.highMap p _)
  rw [k,← h]
  exact j

end Slot


structure Scheduled {i : I} (D : Tower I) (K : Type 1) (B : Request (D.P i) (D.T i)) where
  time : K → D.Slot B
  distinct : ∀ a b, a ≠ b →
    (time a).after ≤ (time b).before ∨ (time b).after ≤ (time a).before

theorem Scheduled.markers (z : D.Scheduled K B) (c : D.Continuous) :
    Nonempty (Markers ((D.inclusion i).send B) K) := by
  have h : ∀ l, ((D.inclusion i).send B).Carried (z.time l).marker :=
    fun l => (z.time l).good c
  refine ⟨⟨fun l => (z.time l).marker,fun e l => (h l).active e,
    fun e l => (h l).horizontal e,fun l => (h l).accepts,
    fun l => (h l).aligns,fun n l => (h l).includes n,?_,?_,?_⟩⟩
  · intro x a b l r j
    obtain ⟨_,k,t⟩ := (h l).profile x a b
    exact (congrArg root (j.unique k)).trans t
  · intro d x a b l r j
    obtain ⟨_,k,t⟩ := (h l).strong d x a b
    exact (congrArg endpt (j.unique k)).trans t
  intro a b k
  rcases z.distinct a b k with l|l
  · exact ((z.time b).apart c (z.time a) l).symm
  exact (z.time a).apart c (z.time b) l

theorem rich (c : D.Continuous) (long : Long I) {E : D.A}
    (schedule : ∀ i, ∀ B : Request (D.P i) (D.T i), D.put i B.ret = E →
      Nonempty (D.Scheduled K B)) : Rich E K := by
  intro A e
  obtain ⟨i,B,rfl⟩ := D.capture long A
  obtain ⟨z⟩ := schedule i B e
  exact z.markers c

end Tower
end
end DiagramStage

#print axioms DiagramStage.Tower.rich
