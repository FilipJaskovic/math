import FJ.SetTheory.PartitionPrinciple.Models.Interpretation.ModelMaps

/-! Transitivity relative to a larger model. The image is closed
under elements. Both languages use ordered pairs preserved by the
inclusion, and each of the two coordinates is a member of a member
of the pair, as for the Kuratowski definition. -/
namespace Material
universe u v
variable {V : Type u} {U : Type v} [Language V] [Language U]
open Language Sets

structure Inside (V : Type u) (U : Type v) [Language V] [Language U] where
  up : V → U
  mem : ∀ {x y}, up x ∈ up y ↔ x ∈ y
  down : ∀ {z x}, z ∈ up x → ∃ y, z = up y
  pairs : ∀ a b, up (pair a b) = pair (up a) (up b)
  parts : ∀ a b : U, ∃ z, z ∈ pair a b ∧ a ∈ z ∧ b ∈ z

namespace Inside
variable [Sets V] [Sets U] (n : Inside V U)
variable {a b r x y z : V} {i j : U}

omit [Sets U] in
theorem inj (k : n.up x = n.up y) : x = y :=
  Sets.ext (fun t => n.mem.symm.trans ((iff_of_eq (congrArg (fun z => n.up t ∈ z) k)).trans n.mem))

section
omit [Sets V] [Sets U]

theorem edgeEq : edge (n.up r) (n.up x) (n.up y) ↔ edge r x y := by
  unfold edge
  rw [← n.pairs,n.mem]

theorem endpoints (k : edge (n.up r) i j) :
    ∃ x y, i = n.up x ∧ j = n.up y ∧ edge r x y := by
  obtain ⟨t,h⟩ := n.down k
  obtain ⟨z,m,u,v⟩ := n.parts i j
  rw [h] at m
  obtain ⟨s,rfl⟩ := n.down m
  obtain ⟨x,rfl⟩ := n.down u
  obtain ⟨y,rfl⟩ := n.down v
  exact ⟨x,y,rfl,rfl,n.edgeEq.mp k⟩

theorem subset : sub (n.up a) (n.up b) ↔ sub a b := by
  constructor
  · exact fun m _ h => n.mem.mp (m _ (n.mem.mpr h))
  intro m i e
  obtain ⟨x,rfl⟩ := n.down e
  exact n.mem.mpr (m _ (n.mem.mp e))

/-- Equality of extensions of two predicates, including the
qualification that no new witnesses occur in the larger model. -/
def same (p : V → Prop) (q : U → Prop) :=
  ∀ i, q i ↔ ∃ x, p x ∧ i = n.up x

theorem elements (a : V) : n.same (el a) (el (n.up a)) := by
  intro i
  constructor
  · intro k
    obtain ⟨x,rfl⟩ := n.down k
    exact ⟨x,n.mem.mp k,rfl⟩
  rintro ⟨x,m,rfl⟩
  exact n.mem.mpr m

end
variable {p : V → Prop} {q : U → Prop}

omit [Sets U] in
theorem here (d : n.same p q) : q (n.up x) ↔ p x := by
  constructor
  · intro m
    obtain ⟨_,l,k⟩ := (d _).mp m
    cases n.inj k
    exact l
  exact fun m => (d _).mpr ⟨_,m,rfl⟩

theorem prodEq (a b : V) : n.up (prod a b) = prod (n.up a) (n.up b) := by
  apply Sets.ext
  intro v
  rw [prod_mem (z:=v) (x:=n.up a)]
  constructor
  · intro k
    obtain ⟨t,rfl⟩ := n.down k
    obtain ⟨x,y,p,q,rfl⟩ := prod_mem.mp (n.mem.mp k)
    exact ⟨_,_,n.mem.mpr p,n.mem.mpr q,n.pairs ..⟩
  rintro ⟨i,j,p,q,rfl⟩
  obtain ⟨x,rfl⟩ := n.down p
  obtain ⟨y,rfl⟩ := n.down q
  rw [← n.pairs,n.mem,product]
  exact ⟨n.mem.mp p,n.mem.mp q⟩

end Inside
end Material
#print axioms Material.Inside.prodEq
