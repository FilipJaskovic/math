import FJ.SetTheory.PartitionPrinciple.Models.Full.Tests

/-! Read paths on arbitrary index sets. The action on the auxiliary
coordinate is free. Every fixed path is decided densely by real bits,
independently of this coordinate. -/

namespace DiagramForcing
open DiagramStage.Construction DiagramSelection LocalClasses
open LiftedProbe (Order)
noncomputable section
variable [ArraySize] {I G Ω : Type 1} [Group G] [Action G I] [Action G Ω]
local notation "K" => ArraySize.K

namespace Basis
variable (B : Basis G I K)

structure Trial where
  val : I → K → Bool
  phase : G
  reads : B.base.Read val

theorem Trial.ext {B : Basis G I K} {x y : B.Trial}
    (a : x.val = y.val) (b : x.phase = y.phase) : x = y := by
  cases x
  cases y
  cases a
  cases b
  rfl

instance : Action G B.Trial where
  smul g x := ⟨Ground.put g x.val,g*x.phase,by
    intro i k b h
    apply x.reads
    change (g • B.base).bit i k b
    rwa [B.fixed]⟩
  ident x := Trial.ext (Ground.put_one _) (Group.left x.phase)
  compose g h x := Trial.ext (Ground.put_comp ..) (Group.assoc _ _ x.phase)

def input : Readout G B.Trial I K where
  bit x := x.val
  covariant := by
    intro g x i k
    change x.val (Inv.inv g • (g • i)) k = x.val i k
    rw [cancelAct]

open Classical in
def tagged : Signals G B.Trial I (Probe K I) where
  bit x i
    | .digit a => x.val i a
    | .key z => decide (some i = z.map (x.phase • ·))
  distinct x i j ne := by
    refine ⟨.key (some (Inv.inv x.phase • i)),?_⟩
    simp [undoAct,Ne.symm ne]
  covariant := by
    intro g x i a
    cases a with
    | digit a => exact B.input.covariant g x i a
    | key z =>
      have h : (g • x).phase = g * x.phase := rfl
      cases z with
      | none => simp
      | some j =>
        simp only [h,Option.map,Action.compose,Option.some.injEq]
        exact congrArg (fun b => @decide b (propDecidable b))
          (propext ⟨actInjective g,congrArg (g • ·)⟩)

theorem hasTrial {c : Bits I K} (l : B.base.Extends c) :
    ∃ x : B.Trial, c.Read x.val := by
  classical
  have r : c.Read (fun i k => decide (c.bit i k true)) := by
    intro i k b h
    cases b
    · exact decide_eq_false (fun t => Bool.noConfusion (c.clear h t))
    exact decide_eq_true h
  exact ⟨⟨_,1,fun _ _ _ u => r _ _ _ (l _ _ _ u)⟩,r⟩

variable {D M : Type 1} [Order D] [Action G D] [OrderedAction G D]
    (a : Routes.Fixed G D I) (d : ∀ v : Vertex D, Test.Pick (v.stab G).Elem)

def patterns : Test.Pick (Pattern (Probe K I)) :=
  fun _ h => ⟨Classical.choose h,Classical.choose_spec h⟩

def coding (f : Encoder M) (s : Slots M) : Coding G B.Trial D M :=
  let plan := a.evaluate B.tagged Probe.choose patterns d
  ⟨a.read plan,a.moves plan,f,s⟩

end Basis

namespace Basis
variable (B : Basis G I K) {D M : Type 1} [Order D] [Action G D] [OrderedAction G D]
    (a : Routes.Fixed G D I) (d : ∀ v : Vertex D, Test.Pick (v.stab G).Elem)

theorem decidePath (c : B.Below) (v : Vertex D) (f : Encoder M) (s : Slots M) :
    ∃ b : B.Below, c.val.Extends b.val ∧ ∃ u : B.Trial, b.val.Read u.val ∧
      ∀ y : B.Trial, b.val.Read y.val →
        ((B.coding a d f s).routes u).atV v = ((B.coding a d f s).routes y).atV v := by
  let r := a.base v
  let g := Inv.inv (a.via v)
  let t := Spine.observe (a.test r) B.tagged
  have into (F : I → K → Bool) (h : (g • c.val).Read F) :
      ∃ u : B.Trial, Probe.bits t u = F := by
    have b : B.base.Read F := by
      rw [← B.fixed g]
      exact fun _ _ _ l => h _ _ _ (c.property _ _ _ l)
    exact ⟨⟨F,1,b⟩,rfl⟩
  obtain ⟨u,j,z⟩ := Probe.denseCut t (g • c.val) into
  let x := Inv.inv g • u
  have y : g • x = u := undoAct g u
  have m : c.val.Read x.val := (Bits.shiftRead B.input g c.val x).mp (by rw [y]; exact j)
  obtain ⟨l,k,w⟩ := Probe.pinned t patterns (d r) u z
  have eq (v : B.Trial) : (Inv.inv g • l).Read v.val ↔ l.Read (g • v).val := by
    have h := Bits.shiftRead B.input (Inv.inv g) l (g • v)
    rw [cancelAct] at h
    exact h
  obtain ⟨b,h,e,read⟩ := Bits.addTo m ((eq x).mpr (by rw [y]; exact k))
  refine ⟨⟨b,c.property.next h⟩,h,x,read,?_⟩
  intro other hv
  have a' := w (g • other) ((eq other).mp fun _ _ _ m => hv _ _ _ (e _ _ _ m))
  rw [← y] at a'
  exact congrArg (fun j : (r.stab G).Elem =>
    fun n => a.via v • (j.val • ((a.spine r).step n).root)) a'

end Basis

end
end DiagramForcing
