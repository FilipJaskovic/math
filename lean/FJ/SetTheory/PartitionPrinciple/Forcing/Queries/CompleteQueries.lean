import FJ.SetTheory.PartitionPrinciple.Forcing.Queries.FibreQueries

/-! From dense tests alone to the five graph decisions, with both
supports held fixed. No truth predicate is an input to this step. -/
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

open ArrayOrbit OneFilter
variable {r t : D} {H' : Type 1} [Group H'] [Action H' I] [Action H' (Above t)]
  [OrderedAction H' (Above t)] {Z' : Data J r t H' κ M V A full}
  {R' : Rows J κ t} {a' : Marked J κ}
  {f : Above t → I → Prop}

namespace Alongside

variable [Cuts κ] (B : Alongside Z R a Z' R' a' f) (k : Rules Z) (l : Rules Z')

def binary (P : Bits I κ → Prop) :=
  joint Z R Z' R' P ∨ k.mainTests R P ∨ l.inTests R' P

theorem dense {P : Bits I κ → Prop} (h : binary (R:=R) (R':=R') k l P)
    (c : Bits I κ) : c.Dense P :=
  h.elim (fun x => joint_dense x c) (fun x =>
    x.elim (fun y => k.main_dense R y c) (fun z => l.in_dense R' z c))

theorem collect (gen : ∀ P, binary (R:=R) (R':=R') k l P → ∃ c, c.Read F ∧ P c)
    (live : a.bits.Read F) (length : DiagramForcing.Ample κ κ)
    (many : DiagramForcing.Ample κ M) :
    Function.Injective F ∧ B.witnessed (k.mainClauses R B.start) (l.goIn R' B.openAt) F := by
  have seen : a'.bits.Read F := B.keep ▸ live
  obtain ⟨⟨o,h⟩,_⟩ := BinaryTests.collect (Z:=Z) (R:=R)
    (fun _ m => gen _ (.inl (.inl m))) B.start live length many
  obtain ⟨⟨v,t⟩,_⟩ := BinaryTests.collect (Z:=Z') (R:=R')
    (fun _ m => gen _ (.inl (.inr m))) B.openAt seen length many
  exact B.check k l _ _ (fun _ m => gen _ (.inl m)) live length many
    (k.main_read B.start B.stable o h (fun _ m => gen _ (.inr (.inl m))))
    (l.in_read B.openAt B.fixed' v t (fun _ m => gen _ (.inr (.inr m))))

end Alongside
end Ground
end
end DiagramForcing
open DiagramForcing.Ground.Alongside
#print axioms dense
#print axioms collect
