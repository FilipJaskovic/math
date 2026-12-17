import FJ.SetTheory.PartitionPrinciple.Models.Interpretation.ModelClassTransfer

/-! The tests that suffice in the larger structure. Objects bound
by existentials here are required to have names in the inner model.
The index of a cover is chosen along with the cover. -/
namespace Material
universe u v
variable {V : Type u} {U : Type v} [Language V] [Language U]
open Language Sets

namespace Inside
variable [Sets V] [Sets U] (n : Inside V U)
variable {a b r x y z : V} {i j : U}

variable {B H d e l : V}

def five (d e H B : V) :=
  (∃ a l, sub (n.up d) (n.up a) ∧ OrderOn (n.up a) (n.up l)) ∨
  (∃ i j, Injection (rows (n.up d) (n.up e)) (el (n.up H)) (n.up i) ∧
    Injection (el (n.up H)) (el (n.up d)) (n.up j)) ∨
  (∃ O a b i m j, sub (n.up O) (n.up B) ∧ n.up a ≠ n.up b ∧
    Injection (rows (n.up d) (n.up e)) (both (n.up H) (n.up O)) (n.up i) ∧
    Injection (el (n.up H)) (el (n.up O)) (n.up m) ∧
    Injection (copies (n.up a) (n.up b) (n.up O)) (el (n.up d)) (n.up j))

def comparisons (B H : V) :=
  ∀ d e, sub (n.up d) (n.up B) → Partition (n.up d) (n.up e) → n.five d e H B

theorem alternatives (k : n.comparisons B H) : Alternatives B H := by
  intro d e b p
  have u := n.classes p
  rcases k d e (n.subset.mpr b) (n.partition p) with
    ⟨a,l,t,o⟩|⟨i,j,r,s⟩|⟨O,a,c,i,m,j,t,v,r,y,s⟩
  · exact .inl ⟨a,l,n.subset.mp t,n.order o⟩
  · exact .inr (.inl ⟨i,j,(n.injEq u (n.elements _)).mp r,
      (n.injEq (n.elements _) (n.elements _)).mp s⟩)
  exact .inr (.inr ⟨O,a,c,i,m,j,n.subset.mp t,fun e => v (congrArg n.up e),
    (n.injEq u (n.sorts _ _)).mp r,(n.injEq (n.elements _) (n.elements _)).mp y,
    (n.injEq (n.copiesEq a c O) (n.elements _)).mp s⟩)

def lists (B a : V) :=
  ∀ r, sub (n.up r) (prod (n.up a) (n.up B)) →
    (∀ x, x ∈ n.up a → ∃ y, edge (n.up r) x y) →
      ∃ s t p, OrderOn (n.up s) (n.up t) ∧ single (n.up p) ∧
        ∀ x, x ∈ n.up a → ∃ i y, i ∈ n.up s ∧ edge (n.up p) i y ∧ edge (n.up r) x y

def covers (B : V) := ∀ z, ∃ a l t,
  Cover (n.up B) (n.up z) (n.up a) (n.up l) (n.up t) ∧ n.lists B a

theorem candidates (c : n.lists B a) : Candidates B a := by
  intro r b f
  have m : sub (n.up r) (prod (n.up a) (n.up B)) := by
    rw [← n.prodEq,n.subset]
    exact b
  obtain ⟨s,t,p,o,j,w⟩ := c r m (by
    intro i h
    obtain ⟨x,rfl⟩ := n.down h
    obtain ⟨y,e⟩ := f _ (n.mem.mp h)
    exact ⟨_,n.edgeEq.mpr e⟩)
  refine ⟨s,t,p,n.order o,n.singleEq.mp j,?_⟩
  intro x h
  obtain ⟨i,y,k,u,v⟩ := w _ (n.mem.mpr h)
  obtain ⟨_,_,rfl,rfl,g⟩ := n.endpoints u
  exact ⟨_,_,n.mem.mp k,g,n.edgeEq.mp v⟩

theorem seed (h : n.covers B) : Seed B := by
  intro z
  obtain ⟨a,l,t,k,c⟩ := h z
  refine ⟨a,l,t,⟨n.order k.order,n.singleEq.mp k.one,?_⟩,n.candidates c⟩
  intro x m
  obtain ⟨i,j,y,w,r⟩ := k.hits _ (n.mem.mpr m)
  obtain ⟨_,rfl⟩ := n.down y
  obtain ⟨_,rfl⟩ := n.down w
  rw [← n.pairs] at r
  exact ⟨_,_,n.mem.mp y,n.mem.mp w,n.edgeEq.mp r⟩

end Inside
end Material
#print axioms Material.Inside.alternatives
#print axioms Material.Inside.seed
