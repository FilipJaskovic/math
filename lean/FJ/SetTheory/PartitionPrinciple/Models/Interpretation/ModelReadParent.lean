import FJ.SetTheory.PartitionPrinciple.Models.Interpretation.ModelReadGraph
import FJ.SetTheory.PartitionPrinciple.Models.Interpretation.ModelConclusion
import FJ.SetTheory.PartitionPrinciple.Forcing.LocalClasses.Witness

/-! The parent relation, its separate fibres and the two different
tagged domains occurring in the no-injection test. -/
namespace Material
open SymmetricTree
open Language Sets
universe u
variable {V : Type u} [Language V] [Sets V]
open DiagramForcing LocalClasses
variable [Pairing V] {A : Dictionary} {a : Form}
variable {P Q : a.Val → Prop} {R : a.Val → a.Val → Prop}
  {r x y B H : V}

omit [Pairing V] in
theorem Entries.over (s : Entries A a a R r) {i : a.Val} (t : Read (A.pure a i) y) :
    Displays A a (fun j => R j i) (fun z => edge r z y) := by
  constructor
  · intro j h
    obtain ⟨u,v,c,b,e⟩ := s.occurs _ _ h
    cases t.unique b
    exact ⟨u,e,c⟩
  intro z h
  obtain ⟨j,k,m,u,v⟩ := s.only _ _ h
  cases t.index v
  exact ⟨j,m,u⟩

omit [Pairing V] in
theorem Entries.parent (s : Entries A a a R r) (m : Displays A a Q (el B))
    (h : Displays A a P (el H)) (p : Assemble.OntoRows Q P R) :
    Maps (el B) (el H) r ∧ Onto (el H) r := by
  refine ⟨s.maps m h (fun _ => (p.domain _).symm)
    (fun {i j} v => (p.range _).mp ⟨i,v⟩) p.functions,?_⟩
  intro y k
  obtain ⟨j,v,t⟩ := h.only _ k
  obtain ⟨i,z⟩ := (p.range _).mpr v
  obtain ⟨u,e,_⟩ := (s.over t).occurs _ z
  exact ⟨u,e⟩

theorem Entries.tags (s : Entries A a a R r) (h : Displays A a P (el H)) :
    Displays A (.pair a a) (Assemble.taggedRows P R) (tagged H r) := by
  constructor
  · rintro ⟨i,j⟩ ⟨u,v⟩
    obtain ⟨x,m,t⟩ := h.occurs _ u
    obtain ⟨y,k,l⟩ := (s.over t).occurs _ v
    exact ⟨pair x y,⟨x,y,m,k,rfl⟩,t.paired l⟩
  rintro _ ⟨x,y,m,k,rfl⟩
  obtain ⟨i,u,v⟩ := h.only x m
  obtain ⟨j,g,t⟩ := (s.over v).only _ k
  exact ⟨(i,j),⟨u,g⟩,v.paired t⟩

omit [Sets V] in
theorem Displays.squareOf (h : Displays A a P (el H)) :
    Displays A (.pair a a) (Visible.both _ P) (fun z => ∃ x y, x ∈ H ∧ y ∈ H ∧ z = pair x y) := by
  constructor
  · rintro ⟨i,j⟩ ⟨u,v⟩
    obtain ⟨x,m,t⟩ := h.occurs _ u
    obtain ⟨y,k,l⟩ := h.occurs _ v
    exact ⟨pair x y,⟨x,y,m,k,rfl⟩,t.paired l⟩
  rintro _ ⟨x,y,m,k,rfl⟩
  obtain ⟨i,u,v⟩ := h.only x m
  obtain ⟨j,g,t⟩ := h.only y k
  exact ⟨(i,j),⟨u,g⟩,v.paired t⟩

theorem Displays.square (h : Displays A a P (el H)) :
    Displays A (.pair a a) (Visible.both _ P) (el (prod H H)) := by
  have k := h.squareOf
  have eq : el (prod H H) = fun z => ∃ x y, x ∈ H ∧ y ∈ H ∧ z = pair x y :=
    funext (fun _ => propext prod_mem)
  rwa [eq]

theorem Entries.deny (s : Entries A a a R r) (h : Displays A a P (el H))
    {j : V} {w : Pure} (g : Read w j)
    (u : ¬ Assemble.Injects (Assemble.taggedRows P R) (Visible.both _ P)
      (readsGraph A (.pair a a) (.pair a a) w)) :
    ¬ Injection (tagged H r) (el (prod H H)) j :=
  fun f => u (g.reflect (s.tags h) h.square f)

end Material
#print axioms Material.Entries.parent
#print axioms Material.Entries.deny
