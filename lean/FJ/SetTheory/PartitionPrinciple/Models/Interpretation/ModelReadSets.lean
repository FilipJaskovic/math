import FJ.SetTheory.PartitionPrinciple.Models.Interpretation.ModelReadPairs

/-! Comparison of the entries of a typed name and the elements
of its interpretation. Only entries of the sets in question must
have realizations. -/
namespace Material
open SymmetricTree DiagramForcing
open Language Sets
universe u
variable {V : Type u} [Language V] [Sets V]
variable [Pairing V] {A : Dictionary} {a b : Form}
variable {P : a.Val → Prop} {Q : b.Val → Prop}
  {p q : V → Prop} {R : a.Val → b.Val → Prop} {r x y : V}


structure Displays (A : Dictionary) (a : Form) (P : a.Val → Prop) (p : V → Prop) : Prop where
  occurs : ∀ i, P i → ∃ x, p x ∧ Read (A.pure a i) x
  only : ∀ x, p x → ∃ i, P i ∧ Read (A.pure a i) x

structure Entries (A : Dictionary) (a b : Form) (R : a.Val → b.Val → Prop) (r : V) : Prop where
  occurs : ∀ i j, R i j → ∃ x y, Read (A.pure a i) x ∧ Read (A.pure b j) y ∧ edge r x y
  only : ∀ x y, edge r x y → ∃ i j, R i j ∧ Read (A.pure a i) x ∧ Read (A.pure b j) y

def typedGraph (A : Dictionary) (a b : Form) (R : a.Val → b.Val → Prop) :=
  A.pure (.set (.pair a b)) (fun z => R z.1 z.2)

section
omit [Sets V] [Pairing V]

theorem Read.index {i j : a.Val} (s : Read (A.pure a i) x) (t : Read (A.pure a j) x) :
    i = j := A.faithful a (s.matchAt t)

theorem Read.set (s : Read (A.pure (.set a) P) x) : Displays A a P (el x) where
  occurs i h := s.1 ⟨i,h⟩
  only j h := by
    obtain ⟨i,v⟩ := s.2 j h
    exact ⟨i.val,i.property,v⟩

theorem Displays.read (s : Displays A a P (el x)) : Read (A.pure (.set a) P) x := by
  constructor
  · rintro ⟨i,h⟩
    exact s.occurs i h
  intro v h
  obtain ⟨i,k,l⟩ := s.only v h
  exact ⟨⟨i,k⟩,l⟩

end
omit [Pairing V] in
theorem Displays.mem (s : Displays A a P p) {i : a.Val}
    (u : Read (A.pure a i) x) : P i ↔ p x := by
  constructor
  · intro h
    obtain ⟨_,m,r⟩ := s.occurs i h
    cases u.unique r
    exact m
  intro h
  obtain ⟨_,m,r⟩ := s.only x h
  cases u.index r
  exact m

theorem Read.graph (s : Read (typedGraph A a b R) r) : Entries A a b R r := by
  constructor
  · intro i j h
    obtain ⟨_,m,v⟩ := s.1 ⟨(i,j),h⟩
    obtain ⟨x,y,k,l,rfl⟩ := Read.coords (p:=A.pure a i) (q:=A.pure b j) v
    exact ⟨_,_,k,l,m⟩
  intro x y h
  obtain ⟨⟨⟨i,j⟩,m⟩,v⟩ := s.2 _ h
  obtain ⟨x',y',k,l,e⟩ := Read.coords (p:=A.pure a i) (q:=A.pure b j) v
  obtain ⟨rfl,rfl⟩ := pair_eq e
  exact ⟨i,j,m,k,l⟩

omit [Pairing V] in
theorem Entries.edgeAt (s : Entries A a b R r) {i j}
    (u : Read (A.pure a i) x) (v : Read (A.pure b j) y) : R i j ↔ edge r x y := by
  constructor
  · intro h
    obtain ⟨_,_,m,n,w⟩ := s.occurs i j h
    cases u.unique m
    cases v.unique n
    exact w
  intro h
  obtain ⟨_,_,m,n,w⟩ := s.only x y h
  cases u.index n
  cases v.index w
  exact m

end Material
#print axioms Material.Read.graph
