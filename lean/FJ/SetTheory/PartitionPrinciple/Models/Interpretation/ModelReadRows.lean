import FJ.SetTheory.PartitionPrinciple.Models.Interpretation.ModelReadGraph
import FJ.SetTheory.PartitionPrinciple.Models.Interpretation.ModelFive

/-! The domain and relation queried on the labels determine the
whole material domain and relation if they are subsets of the indicated
sets. The typed row image then gives exactly the quotient. -/
namespace Material
open SymmetricTree
open Language Sets
universe u
variable {V : Type u} [Language V] [Sets V]
open DiagramForcing LocalClasses
variable [Pairing V] {A : Dictionary} {a : Form}
variable {P Q : a.Val → Prop} {R : a.Val → a.Val → Prop}
  {r x y B H : V}

variable {u v : Pure} {d e : V}

omit [Pairing V] in
theorem Displays.restrict (h : Displays A a P (el B)) (m : sub d B)
    (x : Read u d) :
    Displays A a (fun i => P i ∧ Tree.Member (A.pure a i) u) (el d) := by
  constructor
  · rintro i ⟨k,l⟩
    obtain ⟨z,_,s⟩ := h.occurs i k
    exact ⟨z,(x.mem s).mp l,s⟩
  intro z r
  obtain ⟨i,k,t⟩ := h.only _ (m _ r)
  exact ⟨i,⟨k,(x.mem t).mpr r⟩,t⟩

theorem Displays.relation (h : Displays A a P (el B)) (m : sub d B)
    (z : Partition d e) (y : Read v e) :
    Entries A a a (fun i j => (P i ∧ P j) ∧ readsGraph A a a v i j) e := by
  constructor
  · rintro i j ⟨⟨k,l⟩,w⟩
    obtain ⟨x,_,s⟩ := h.occurs _ k
    obtain ⟨t,_,g⟩ := h.occurs _ l
    exact ⟨x,t,s,g,(y.entry s g).mp w⟩
  intro x t k
  obtain ⟨l,w⟩ := z.atDomain k
  obtain ⟨i,g,s⟩ := h.only x (m _ l)
  obtain ⟨j,f,n⟩ := h.only t (m _ w)
  exact ⟨i,j,⟨⟨g,f⟩,(y.entry s n).mpr k⟩,s,n⟩

section
omit [Pairing V]

theorem Entries.row (k : Entries A a a R e)
    {i} (h : Read (A.pure a i) x) {t} (l : classAt e x t) :
    Read (A.pure (.set a) (R i)) t := by
  apply Displays.read
  constructor
  · intro j v
    obtain ⟨_,y,s,u,z⟩ := k.occurs _ _ v
    cases h.unique s
    exact ⟨y,(l _).mpr z,u⟩
  intro y m
  obtain ⟨_,j,v,s,u⟩ := k.only _ _ ((l _).mp m)
  cases h.index s
  exact ⟨j,v,u⟩

theorem Entries.quotient (k : Entries A a a R e) (h : Displays A a P (el d))
    (z : Partition d e) :
    Displays A (.set a) (Assemble.image P R) (rows d e) := by
  constructor
  · rintro _ ⟨i,v,rfl⟩
    obtain ⟨x,l,s⟩ := h.occurs _ v
    obtain ⟨t,m⟩ := z.row x
    exact ⟨t,⟨x,l,m⟩,k.row s m⟩
  rintro t ⟨x,l,m⟩
  obtain ⟨i,v,s⟩ := h.only _ l
  exact ⟨_,⟨i,v,rfl⟩,k.row s m⟩

omit [Sets V] in
theorem Displays.union (h : Displays A a P (el B)) (k : Displays A a Q (el H)) :
    Displays A a (fun i => P i ∨ Q i) (both B H) := by
  constructor
  · rintro i (m|m)
    · obtain ⟨x,l,v⟩ := h.occurs _ m
      exact ⟨x,.inl l,v⟩
    obtain ⟨x,l,v⟩ := k.occurs _ m
    exact ⟨x,.inr l,v⟩
  rintro x (m|m)
  · obtain ⟨i,l,v⟩ := h.only _ m
    exact ⟨i,.inl l,v⟩
  obtain ⟨i,l,v⟩ := k.only _ m
  exact ⟨i,.inr l,v⟩

omit [Sets V] in
theorem Displays.disjoint (h : Displays A a P (el B)) (k : Displays A a Q (el H))
    (f : ∀ i, Q i → ¬P i) : ∀ x, x ∈ B → x ∉ H := by
  intro x l m
  obtain ⟨i,s,g⟩ := h.only _ l
  obtain ⟨j,t,y⟩ := k.only _ m
  cases g.index y
  exact f _ t s

end
end Material
#print axioms Material.Entries.quotient
