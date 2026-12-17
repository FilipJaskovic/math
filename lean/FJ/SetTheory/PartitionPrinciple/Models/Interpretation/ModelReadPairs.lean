import FJ.SetTheory.PartitionPrinciple.Models.Interpretation.ModelRead

/-! Pairing and Kuratowski ordered pairs for reading evaluated
graph names. Both the introduction and inversion laws are needed. -/
namespace Material
open SymmetricTree
open Language Sets
universe u
variable {V : Type u} [Language V] [Sets V]

class Pairing (V : Type u) [Language V] where
  two : V → V → V
  mem : ∀ {x y t}, t ∈ two x y ↔ t = x ∨ t = y
  eq : ∀ x y, pair x y = two (two x x) (two x y)
  merge : ∀ x y : V, ∃ w, sub x w ∧ sub y w

namespace Read
variable [Pairing V] {p q r : Pure} {a b c : V}

omit [Sets V] in
theorem two (s : Read p a) (t : Read q b) :
    Read (Tree.both PUnit.unit p q) (Pairing.two a b) := by
  constructor
  · intro i
    cases i
    · exact ⟨a,Pairing.mem.mpr (.inl rfl),s⟩
    exact ⟨b,Pairing.mem.mpr (.inr rfl),t⟩
  intro x h
  rcases Pairing.mem.mp h with rfl|rfl
  · exact ⟨.lo,s⟩
  exact ⟨.hi,t⟩

omit [Sets V] in
theorem paired (s : Read p a) (t : Read q b) : Read (Tree.pair PUnit.unit p q) (pair a b) := by
  rw [Pairing.eq]
  exact (s.two s).two (s.two t)

theorem coords (s : Read (Tree.pair PUnit.unit p q) c) :
    ∃ a b, Read p a ∧ Read q b ∧ c = pair a b := by
  obtain ⟨k,_,m⟩ := s.1 .hi
  change Read (Tree.both PUnit.unit p q) k at m
  obtain ⟨a,_,x⟩ := m.1 .lo
  obtain ⟨b,_,y⟩ := m.1 .hi
  change Read p a at x
  change Read q b at y
  exact ⟨a,b,x,y,s.unique (x.paired y)⟩

theorem entry (s : Read r c) (x : Read p a) (y : Read q b) :
    Tree.Member (Tree.pair PUnit.unit p q) r ↔ edge c a b := s.mem (x.paired y)

theorem getEdge (s : Read r c) (h : Tree.Member (Tree.pair PUnit.unit p q) r) :
    ∃ a b, Read p a ∧ Read q b ∧ edge c a b := by
  obtain ⟨_,m,t⟩ := s.below h
  obtain ⟨_,_,x,y,rfl⟩ := t.coords
  exact ⟨_,_,x,y,m⟩

omit [Sets V] [Pairing V] in
theorem liftEdge (s : Read r c) (h : edge c a b) :
    ∃ v, Tree.Member v r ∧ Read v (pair a b) := s.above h

end Read
end Material
#print axioms Material.Read.coords
