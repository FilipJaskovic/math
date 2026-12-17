import FJ.SetTheory.PartitionPrinciple.Forcing.Queries.BothPowers

/-! The parent coding clauses for an arbitrary countable set of coordinates. -/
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

open ArrayOrbit LabelQuery
namespace Rules
variable [Cuts κ] (k : Rules Z) (R : Rows J κ q)
  {K E : Type 1} (pack : K → (E → M) → M)
  (inj : ∀ {a b x y}, pack a x = pack b y → a = b ∧ x = y)
  (e : a.dia = p)

def parentLines := Fixing.translateLabels H (k.goPower pack e)

def parentTests (P : Bits I κ → Prop) :=
  ArrayTest Z R P ∨ Program.required (H:=H) (k.manyInto pack) (fun _ _ => True) P

theorem parentDense {P} (h : k.parentTests R pack P) (c : Bits I κ) : c.Dense P :=
  h.elim (fun z => arrayDense Z R z c) (fun z => Program.dense _ _ z c)

open DiagramStage.Construction CountableGround.Closure
theorem parentBound [Capacity M] (h : TestBudget Z R) (d : Size M K) (v : Size Nat E) :
    Small M (k.parentTests R pack) :=
  h.array.either (h.fromLabel k (h.tagged d v) h.parents (fun _ => trivial))

include inj in
theorem collectParents
    (gen : ∀ P, k.parentTests R pack P → ∃ d, d.Read F ∧ P d) (live : a.bits.Read F)
    (length : DiagramForcing.Ample κ κ)
    (many : DiagramForcing.Ample κ M) :
    Checked (Tokens.simple (packets K E (inParents Z))) (Tokens.simple (inParents Z))
      ((k.parentLines pack e).slice (fun c => c.val.Read F)) := by
  obtain ⟨o,h⟩ := ArrayOrbit.present (Z:=Z) (R:=R) e live
    (fun _ m => gen _ (.inl m)) length many
  let u : o.Member := ⟨F,h⟩
  have t : evaluated (Z.basis e) (fun d : ArrayOrbit Z R a => k.parentsPower d pack inj)
      (k.goPower pack e) (fun _ _ => True) F := by
    apply Program.evaluate (k.manyInto pack) (Z.basis e) _ o h (o.live _ h)
      (fun _ m => gen _ (.inr m))
    exact fun v r w _ i => (k.recipe_correct o v).assign_iff
      (ofPower pack inj Z v) (ofParents Z v) r w i
  exact k.power o e pack inj u _ (atLabels _ _ _ h t)

end Rules
end Ground
end
end DiagramForcing
