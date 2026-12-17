import FJ.SetTheory.PartitionPrinciple.Models.Interpretation.ModelReadSets

/-! Transfer injection tests between the two presentations. In
the reverse implication read a proposed graph by the membership
queries of the forcing proof. No typed name is needed for it. -/
namespace Material
open SymmetricTree DiagramForcing
open Language Sets
universe u
variable {V : Type u} [Language V] [Sets V]
variable [Pairing V] {A : Dictionary} {a b : Form}
variable {P : a.Val → Prop} {Q : b.Val → Prop}
  {p q : V → Prop} {R : a.Val → b.Val → Prop} {r x y : V}

section
omit [Pairing V]

theorem Entries.maps (s : Entries A a b R r)
    (h : Displays A a P p) (k : Displays A b Q q)
    (d : ∀ z, P z ↔ Assemble.dom R z)
    (w : ∀ {i j}, R i j → Q j) (v : Assemble.single R) : Maps p q r := by
  constructor
  · intro x
    constructor
    · intro m
      obtain ⟨i,u,t⟩ := h.only _ m
      obtain ⟨j,g⟩ := (d _).mp u
      obtain ⟨x',y,h',_,e⟩ := s.occurs _ _ g
      cases t.unique h'
      exact ⟨y,e⟩
    rintro ⟨y,e⟩
    obtain ⟨i,j,u,t,_⟩ := s.only _ _ e
    exact (h.mem t).mp ((d i).mpr ⟨j,u⟩)
  · intro x y e
    obtain ⟨_,_,u,_,t⟩ := s.only _ _ e
    exact (k.mem t).mp (w u)
  intro _ _ _ i j
  obtain ⟨_,_,u,l,t⟩ := s.only _ _ i
  obtain ⟨_,_,c,m,z⟩ := s.only _ _ j
  cases l.index m
  cases v u c
  exact t.unique z

theorem Entries.injection (s : Entries A a b R r)
    (h : Displays A a P p) (k : Displays A b Q q)
    (f : Assemble.Injects P Q R) : Injection p q r := by
  refine ⟨s.maps h k f.defined f.within f.function,?_⟩
  intro _ _ _ i j
  obtain ⟨_,_,u,l,t⟩ := s.only _ _ i
  obtain ⟨_,_,c,m,z⟩ := s.only _ _ j
  cases t.index z
  cases f.unique u c
  exact l.unique m

end

def readsGraph (A : Dictionary) (a b : Form) (w : Pure) (i : a.Val) (j : b.Val) :=
  Tree.Member (Tree.pair PUnit.unit (A.pure a i) (A.pure b j)) w

theorem Read.reflect {w : Pure} (s : Read w r)
    (h : Displays A a P p) (k : Displays A b Q q)
    (f : Injection p q r) : Assemble.Injects P Q (readsGraph A a b w) := by
  constructor
  · intro i
    constructor
    · intro l
      obtain ⟨x,u,v⟩ := h.occurs _ l
      obtain ⟨y,e⟩ := f.apply u
      obtain ⟨j,_,t⟩ := k.only _ (f.dst e)
      exact ⟨j,(s.entry v t).mpr e⟩
    rintro ⟨j,e⟩
    obtain ⟨_,_,v,_,g⟩ := s.getEdge e
    exact (h.mem v).mpr (f.src g)
  · intro _ _ e
    obtain ⟨_,_,_,t,g⟩ := s.getEdge e
    exact (k.mem t).mpr (f.dst g)
  · intro _ _ _ i j
    obtain ⟨_,_,l,t,e⟩ := s.getEdge i
    obtain ⟨_,_,m,z,g⟩ := s.getEdge j
    cases l.unique m
    cases f.val e g
    exact t.index z
  intro _ _ _ i j
  obtain ⟨_,_,l,t,e⟩ := s.getEdge i
  obtain ⟨_,_,m,z,g⟩ := s.getEdge j
  cases t.unique z
  cases f.inj e g
  exact l.index m

end Material
#print axioms Material.Entries.injection
#print axioms Material.Read.reflect
