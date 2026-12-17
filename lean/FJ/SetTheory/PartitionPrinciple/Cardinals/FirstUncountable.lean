import FJ.SetTheory.PartitionPrinciple.Cardinals.Powers

/-! The actual von Neumann first uncountable ordinal in the material model.
We include both its elementwise description and the comparison with
arbitrary internal wellorders. -/
namespace Material.Cardinals
open Language Sets
noncomputable section
universe u
variable {V : Type u} [Language V] [Sets V] [Base V]

def TransitiveSet (X : V) := ∀ x, x ∈ X → sub x X

/-- In a well-founded universe, a transitive set of transitive sets is
an ordinal. Its predecessors are precisely its elements. -/
structure FirstUncountable (o K : V) : Prop where
  naturals : Omega o
  transitive : TransitiveSet K
  ordinals : ∀ x, x ∈ K → TransitiveSet x
  short : ∀ x, x ∈ K → x ≼ o
  long : ¬K ≼ o
  order : WO K
  bound : ∀ A, WO A → ¬K ≼ A → A ≼ o

end
end Material.Cardinals
