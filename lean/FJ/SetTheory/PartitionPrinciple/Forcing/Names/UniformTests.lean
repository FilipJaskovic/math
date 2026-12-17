import FJ.SetTheory.PartitionPrinciple.Forcing.LocalClasses.UniformGraphs

/-! One set of tests on binary conditions suffices for all
translates and for the decisions requested by the diagram poset. -/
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

namespace BinaryTests

variable {Z : Data J p q H κ M V A full} {R : Rows J κ q} {a : Marked J κ}

def required (Z : Data J p q H κ M V A full) (R : Rows J κ q) (P : Bits I κ → Prop) :=
  ArrayTest Z R P ∨
    ∃ r : Above q, ∃ X Y, R.stock.allows X ∧ R.stock.allows Y ∧ P = distinguishes r.val X Y

theorem dense {P : Bits I κ → Prop} (h : required Z R P) (c : Bits I κ) : c.Dense P := by
  rcases h with h | ⟨r,X,Y,_,_,rfl⟩
  · exact arrayDense Z R h c
  exact comparisonDense Z.wide r.val X Y c

def meets (Z : Data J p q H κ M V A full) (R : Rows J κ q) (F : I → κ → Bool) :=
  ∀ P, required Z R P → ∃ c : Bits I κ, c.Read F ∧ P c

theorem collect (gen : meets Z R F) (base : a.dia = p) (l : a.Live F)
    (length : DiagramForcing.Ample κ κ)
    (many : DiagramForcing.Ample κ M) :
    (∃ o : ArrayOrbit Z R a, o.inside F) ∧ R.checks F := by
  constructor
  · exact ArrayOrbit.present base l (fun _ t => gen _ (.inl t)) length many
  exact fun r X Y x y => gen _ (.inr ⟨r,X,Y,x,y,rfl⟩)

end BinaryTests
end Ground
end
end DiagramForcing
open DiagramForcing.Ground.BinaryTests
#print axioms dense
#print axioms collect
