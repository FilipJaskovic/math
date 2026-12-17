import FJ.SetTheory.PartitionPrinciple.Cardinals.FirstUncountable

/-! Successor cardinals of wellordered sets in the material model. -/
namespace Material.Cardinals
open Language Sets
noncomputable section
universe u
variable {V : Type u} [Language V] [Sets V]

structure NextOrdinal (A K : V) : Prop where
  transitive : TransitiveSet K
  ordinals : ∀ x, x ∈ K → TransitiveSet x
  short : ∀ x, x ∈ K → x ≼ A
  long : ¬K ≼ A
  order : WO K
  bound : ∀ T, WO T → ¬K ≼ T → T ≼ A

theorem NextOrdinal.replace {A B K : V} (v : NextOrdinal A K) (t : A ≈ₛ B) :
    NextOrdinal B K :=
  ⟨v.transitive,v.ordinals,fun x i => (v.short x i).trans t.fwd,
    fun h => v.long (h.trans t.bwd),v.order,fun X z b => (v.bound X z b).trans t.fwd⟩

end
end Material.Cardinals
