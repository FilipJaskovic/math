import FJ.SetTheory.PartitionPrinciple.Forcing.Queries.PatternQuery

/-! Undo the fixed orbit transport before testing a pattern. On
indices this means applying the transport in the forward direction.
The result is a recipe with only ground fields. -/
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


namespace Rules
variable [Cuts κ] (k : Rules Z) (o : ArrayOrbit Z R a)

def instructions (v : Vertex (Above q)) (n : Nat) (s : Above q) : Query I κ :=
  let b := Z.paths.base v
  let g := Z.paths.via v
  Query.any (b.stab H).Elem fun h =>
    (PatternQuery.selector (Z.paths.test b) (g • ·)
      k.cut k.patterns (k.stabilizers b) h).both
      (.fact (g • (h.val • ((Z.paths.spine b).step n).root) = s))

def recipe : Recipe I κ (Above q) M where
  route := k.instructions
  encode := Z.encoder.run
  order := ⟨k.lt,k.wf,k.codes.le⟩

theorem instructions_iff (u : o.Member) (v : Vertex (Above q)) (n : Nat) (s : Above q) :
    (k.instructions v n s).holds u.val ↔
      ((k.route o).routes u).atV v n = s := by
  let b := Z.paths.base v
  let g := Z.paths.via v
  let t := Spine.observe (Z.paths.test b) o.arrays.sig
  have h : ∀ i x, t.bit (Inv.inv g • u) i x = u.val (g • i) x := by
    intro i x
    have e := o.arrays.covariant g (Inv.inv g • u) i x
    rw [undoAct] at e
    exact e.symm
  let j := t.selected k.cut.take k.patterns.take (k.stabilizers b).take (Inv.inv g • u)
  have w := PatternQuery.select_iff (Z.paths.test b) (g • ·) t
    (Inv.inv g • u) rfl h k.cut k.patterns (k.stabilizers b)
  constructor
  · rintro ⟨l,p⟩
    obtain ⟨z,r⟩ := Query.holds_both.mp p
    have e : j = l := (w l).mp z
    subst l
    exact r
  intro r
  exact ⟨j,Query.holds_both.mpr ⟨(w j).mpr rfl,r⟩⟩

theorem recipe_correct (u : o.Member) : k.recipe.Correct u.val (k.route o) u :=
  ⟨k.instructions_iff o u,rfl,⟨k.order,k.codes,rfl,rfl,rfl⟩⟩

end Rules
end Ground
end
end DiagramForcing
#print axioms DiagramForcing.Ground.Rules.recipe_correct
