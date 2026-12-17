import FJ.SetTheory.PartitionPrinciple.Forcing.Queries.AssignmentQuery
import FJ.SetTheory.PartitionPrinciple.Forcing.Names.TruthAt

/-! Produce the clauses required by TruthAt from fixed query trees.
Only the trees with permitted ground tokens contribute dense tests.
The same condition set handles all changes of orbit representative. -/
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
variable {p : D}

open Arrays Rows.Presentation Language

variable {Z : Data J p q H κ M V A full} {R : Rows J κ q} {a : Marked J κ}


namespace ArrayOrbit
variable {W : Type 1}

abbrev Program (I κ D W : Type 1) := D → W → I → Query I κ

namespace Program

variable (C : Program I κ (Above q) W) (B : Basis H I κ)
  (allowed : Above q → W → Prop)

def clauses : Clauses B.Below (Above q) W I :=
  fun d r w i => (C r w i).cert d.val

def required (P : Bits I κ → Prop) :=
  ∃ r w, allowed r w ∧ ∃ i v, (C r w i).asks v ∧
    ∃ g : H, P = Bits.decidedAt v.splits g

def meets (F : I → κ → Bool) :=
  ∀ P, required (H:=H) C allowed P → ∃ c, c.Read F ∧ P c

omit [Action H (Above q)] [OrderedAction H (Above q)] in
theorem dense {P : Bits I κ → Prop} (h : required (H:=H) C allowed P) (c : Bits I κ) :
    c.Dense P := by
  obtain ⟨_,_,_,_,_,_,_,rfl⟩ := h
  exact Bits.decidedDense _ _ _

omit [Action H (Above q)] [OrderedAction H (Above q)] in
theorem translated (live : B.base.Read F) (gen : meets (H:=H) C allowed F) (g : H)
    (r : Above q) (w : W) (hw : allowed r w) (i : I) :
    (C r w i).holds (put g F) ↔
      ∃ d, d.val.Read (put g F) ∧ clauses C B d r w i := by
  have h : B.base.Read (put g F) := by
    have t := (Shift.read (F:=F) ⟨g⟩ B.base).mpr live
    change (g • B.base).Read (put g F) at t
    rwa [B.fixed] at t
  have l : (C r w i).meets (put g F) := by
    intro v k
    exact Bits.decides _ ⟨g⟩ B.base (gen _ ⟨r,w,hw,i,v,k,g,rfl⟩) h (v.dense _)
  rw [(C r w i).truth h l]
  exact ⟨fun ⟨d,k,e,m⟩ => ⟨⟨d,e⟩,k,m⟩, fun ⟨d,k,m⟩ => ⟨d.val,k,d.property,m⟩⟩

theorem evaluate (o : ArrayOrbit Z R a) (inside : o.inside F)
    (live : B.base.Read F) (gen : meets (H:=H) C allowed F)
    (Q : ∀ o : ArrayOrbit Z R a, o.Member → Above q → W → I → Prop)
    (reads : ∀ (u : o.Member) r w, allowed r w → ∀ i,
      (C r w i).holds u.val ↔ Q o u r w i) :
    evaluated B Q (clauses C B) allowed F := by
  intro g r w h i
  let u : o.Member := ⟨put g F,o.closed g _ inside⟩
  exact (o.same (fun b v => Q b v r w i) u).trans
    ((reads u r w h i).symm.trans (translated C B allowed live gen g r w h i))

end Program
end ArrayOrbit
end Ground
end
end DiagramForcing
open DiagramForcing.Ground.ArrayOrbit.Program
#print axioms dense
#print axioms evaluate
