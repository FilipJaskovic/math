import FJ.SetTheory.PartitionPrinciple.Models.Interpretation.ModelRead
import FJ.SetTheory.PartitionPrinciple.Models.Interpretation.ModelInside

/-! A realization of a given tree on an element of the inner
structure can be verified on either side of the inclusion. The
statement is for one tree, with no hypothesis on name ranks. -/
namespace Material
universe u v
variable {V : Type u} {U : Type v} [Language V] [Language U]
open Language Sets

open SymmetricTree
namespace Inside
variable (n : Inside V U)

theorem read {p : Pure} {x : V} : Read p (n.up x) ↔ Read p x := by
  induction p generalizing x with
  | node ι f g ih =>
    constructor
    · intro v
      constructor
      · intro i
        obtain ⟨a,b,t⟩ := v.1 i
        obtain ⟨y,rfl⟩ := n.down b
        exact ⟨y,n.mem.mp b,(ih i).mp t⟩
      intro y h
      obtain ⟨i,k⟩ := v.2 _ (n.mem.mpr h)
      exact ⟨i,(ih i).mp k⟩
    intro v
    constructor
    · intro i
      obtain ⟨y,b,t⟩ := v.1 i
      exact ⟨n.up y,n.mem.mpr b,(ih i).mpr t⟩
    intro y h
    obtain ⟨z,rfl⟩ := n.down h
    obtain ⟨i,k⟩ := v.2 z (n.mem.mp h)
    exact ⟨i,(ih i).mpr k⟩

end Inside
end Material
#print axioms Material.Inside.read
