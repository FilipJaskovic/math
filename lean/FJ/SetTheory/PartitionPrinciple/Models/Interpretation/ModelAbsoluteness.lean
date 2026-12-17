import FJ.SetTheory.PartitionPrinciple.Models.Interpretation.ModelInside

/-! An edge of a given graph in the larger structure already has
both endpoints in the smaller one. Thus there is no quantification
over new graphs in these absoluteness lemmas. -/
namespace Material
universe u v
variable {V : Type u} {U : Type v} [Language V] [Language U]
open Language Sets

namespace Inside
variable [Sets V] [Sets U] (n : Inside V U)
variable {a b r x y z : V} {i j : U}

variable {p t : V → Prop} {q s : U → Prop}
section
omit [Sets U]

theorem singleEq : single (n.up r) ↔ single r := by
  constructor
  · exact fun h _ _ _ a b => n.inj (h _ _ _ (n.edgeEq.mpr a) (n.edgeEq.mpr b))
  intro h i j k a b
  obtain ⟨_,_,rfl,rfl,m⟩ := n.endpoints a
  obtain ⟨_,_,e,rfl,l⟩ := n.endpoints b
  cases n.inj e
  exact congrArg n.up (h _ _ _ m l)

theorem distinctEq : distinct (n.up r) ↔ distinct r := by
  constructor
  · exact fun h _ _ _ a b => n.inj (h _ _ _ (n.edgeEq.mpr a) (n.edgeEq.mpr b))
  intro h i j k a b
  obtain ⟨_,_,rfl,rfl,m⟩ := n.endpoints a
  obtain ⟨_,_,rfl,e,l⟩ := n.endpoints b
  cases n.inj e
  exact congrArg n.up (h _ _ _ m l)

theorem mapEq (a : n.same p q) (b : n.same t s) :
    Maps q s (n.up r) ↔ Maps p t r := by
  constructor
  · intro f
    refine ⟨?_,fun _ _ h => (n.here b).mp (f.dst (n.edgeEq.mpr h)),n.singleEq.mp f.unique⟩
    intro x
    constructor
    · intro m
      obtain ⟨_,g⟩ := f.apply ((n.here a).mpr m)
      obtain ⟨_,y,e,_,u⟩ := n.endpoints g
      cases n.inj e
      exact ⟨y,u⟩
    rintro ⟨y,g⟩
    exact (n.here a).mp (f.src (n.edgeEq.mpr g))
  intro f
  refine ⟨?_,?_,n.singleEq.mpr f.unique⟩
  · intro i
    constructor
    · intro e
      obtain ⟨x,m,rfl⟩ := (a _).mp e
      obtain ⟨y,g⟩ := f.apply m
      exact ⟨_,n.edgeEq.mpr g⟩
    rintro ⟨_,g⟩
    obtain ⟨x,y,rfl,rfl,u⟩ := n.endpoints g
    exact (n.here a).mpr (f.src u)
  intro _ _ g
  obtain ⟨_,_,rfl,rfl,u⟩ := n.endpoints g
  exact (n.here b).mpr (f.dst u)

theorem injEq (a : n.same p q) (b : n.same t s) :
    Injection q s (n.up r) ↔ Injection p t r :=
  ⟨fun f => ⟨(n.mapEq a b).mp f.toMaps,n.distinctEq.mp f.separates⟩,
   fun f => ⟨(n.mapEq a b).mpr f.toMaps,n.distinctEq.mpr f.separates⟩⟩

end
theorem productSame (a b : V) :
    n.same (el (prod a b)) (el (prod (n.up a) (n.up b))) := by
  rw [← n.prodEq]
  exact n.elements _

end Inside
end Material
#print axioms Material.Inside.injEq
