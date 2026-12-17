import FJ.SetTheory.PartitionPrinciple.Models.SymmetricNames.TupleCertificate
import FJ.SetTheory.PartitionPrinciple.Models.Interpretation.ModelMaps

/-! Reading one value of a name as a material set. The relation
can be partial on the universe of trees. Nothing chooses a tree for
every set of the model, or a material set for every external tree. -/
namespace Material
open SymmetricTree
open Language Sets
universe u
variable {V : Type u} [Language V] [Sets V]

def Read : Pure → V → Prop
  | .node _ _ f, a =>
    (∀ i, ∃ b, b ∈ a ∧ Read (f i) b) ∧ (∀ b, b ∈ a → ∃ i, Read (f i) b)

namespace Read
variable {p q : Pure} {a b : V}

omit [Sets V] in
theorem change (s : Read p a) (h : p ≈ₜ q) : Read q a := by
  induction p generalizing q a with
  | node ι _ f ih =>
    cases q with
    | node α _ g =>
      obtain ⟨r,k⟩ := Tree.matching.mp h
      constructor
      · intro j
        obtain ⟨i,_,l⟩ := k j
        obtain ⟨b,m,x⟩ := s.1 i
        exact ⟨b,m,ih i x l⟩
      intro b m
      obtain ⟨i,x⟩ := s.2 b m
      obtain ⟨j,_,l⟩ := r i
      exact ⟨j,ih i x l⟩

theorem same (s : Read p a) (t : Read q b) (h : p ≈ₜ q) : a = b := by
  have r := t.change h.symm
  clear t h
  induction p generalizing a b with
  | node ι _ f ih =>
    apply Sets.ext
    intro u
    constructor
    · intro m
      obtain ⟨i,v⟩ := s.2 u m
      obtain ⟨z,k,y⟩ := r.1 i
      cases ih i v y
      exact k
    intro m
    obtain ⟨i,v⟩ := r.2 u m
    obtain ⟨z,k,y⟩ := s.1 i
    cases ih i v y
    exact k

theorem unique (s : Read p a) (t : Read p b) : a = b := s.same t (Tree.Eqv.refl p)

omit [Sets V] in
theorem matchAt (s : Read p a) (t : Read q a) : p ≈ₜ q := by
  induction p generalizing q a with
  | node ι _ f ih =>
    cases q with
    | node α _ g =>
      apply Tree.matching.mpr
      constructor
      · intro i
        obtain ⟨b,k,u⟩ := s.1 i
        obtain ⟨j,v⟩ := t.2 _ k
        exact ⟨j,Subsingleton.elim _ _,ih i u v⟩
      intro j
      obtain ⟨b,k,u⟩ := t.1 j
      obtain ⟨i,v⟩ := s.2 _ k
      exact ⟨i,Subsingleton.elim _ _,ih i v u⟩

omit [Sets V] in
theorem below (s : Read p a) (h : Tree.Member q p) : ∃ b, b ∈ a ∧ Read q b := by
  cases p with
  | node ι _ f =>
    obtain ⟨i,e⟩ := h
    obtain ⟨b,m,t⟩ := s.1 i
    exact ⟨b,m,t.change e.symm⟩

omit [Sets V] in
theorem above (s : Read p a) (h : b ∈ a) : ∃ q, Tree.Member q p ∧ Read q b := by
  cases p with
  | node ι _ f =>
    obtain ⟨i,t⟩ := s.2 _ h
    exact ⟨f i,⟨i,Tree.Eqv.refl _⟩,t⟩

theorem mem (s : Read p a) (t : Read q b) : Tree.Member q p ↔ b ∈ a := by
  constructor
  · intro h
    obtain ⟨_,m,c⟩ := s.below h
    cases t.unique c
    exact m
  intro h
  obtain ⟨_,m,c⟩ := s.above h
  exact Tree.Member.respects (c.matchAt t) (Tree.Eqv.refl _) m

end Read
end Material
#print axioms Material.Read.mem
