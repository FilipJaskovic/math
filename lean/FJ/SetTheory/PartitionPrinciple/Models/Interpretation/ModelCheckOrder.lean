import FJ.SetTheory.PartitionPrinciple.Models.Interpretation.ModelReadGraph
import FJ.SetTheory.PartitionPrinciple.Models.Interpretation.ModelChoice

/-! A ground wellordered alphabet and its ground order, each
represented by a single check constant. No choice of codes for
classes of the quotient is needed. -/
namespace Material
open SymmetricTree
open Language Sets
universe u
variable {V : Type u} [Language V] [Sets V]

open DiagramForcing
variable [Pairing V] {A : Dictionary} {a l : V} {E : Type 1}

def checkSet (A : Dictionary) (E : Type 1) :=
  A.pure (.set (.check E)) (fun _ => True)

def checkOrder (A : Dictionary) (E : Type 1) [Assemble.WellOrdered E] :=
  typedGraph A (.check E) (.check E) (fun i j : E => i ≤ j)

structure Indexing (A : Dictionary) (E : Type 1) (a l : V) : Prop where
  tags : Read (checkSet A E) a
  order : OrderOn a l

namespace Indexing
omit [Pairing V] [Sets V] in
theorem occurs (z : Indexing A E a l) (i : E) :
    ∃ x, x ∈ a ∧ Read ((A E).code i) x :=
  (Read.set z.tags).occurs i trivial

omit [Pairing V] [Sets V] in
theorem only (z : Indexing A E a l) {x : V} (m : x ∈ a) :
    ∃ i, Read ((A E).code i) x := by
  obtain ⟨i,_,t⟩ := (Read.set z.tags).only _ m
  exact ⟨i,t⟩

theorem read [Assemble.WellOrdered E] (h : Read (checkSet A E) a)
    (t : Read (checkOrder A E) l) : Indexing A E a l := by
  have s : Displays A (.check E) (fun _ => True) (el a) := Read.set h
  have m : Entries A (.check E) (.check E) (fun i j : E => i ≤ j) l := Read.graph t
  refine ⟨h,⟨?_,?_⟩⟩
  · intro x y f g k r
    obtain ⟨i,_,u⟩ := s.only x f
    obtain ⟨j,_,v⟩ := s.only y g
    have q : (i : E) = j := @Assemble.WellOrdered.antisymm E _ i j
      ((m.edgeAt u v).mpr k) ((m.edgeAt v u).mpr r)
    cases q
    exact u.unique v
  rintro b f ⟨x,k⟩
  let P (i : E) := ∃ y, y ∈ b ∧ Read ((A E).code i) y
  obtain ⟨i,_,u⟩ := s.only _ (f _ k)
  obtain ⟨j,⟨y,r,v⟩,w⟩ := Assemble.WellOrdered.least P ⟨i,x,k,u⟩
  refine ⟨y,r,?_⟩
  intro z g
  obtain ⟨i',_,v'⟩ := s.only _ (f _ g)
  exact (m.edgeAt v v').mp (w i' ⟨z,g,v'⟩)

end Indexing

def enumerate (A : Dictionary) (a : Form) (f : E → a.Val) :=
  Tree.node E (fun _ => PUnit.unit) (fun i => Tree.pair PUnit.unit ((A E).code i) (A.pure a (f i)))

namespace Read
variable {u : Form} {f : E → u.Val} {r : V}
theorem listed (k : Read (enumerate A u f) r) (i : E) :
    ∃ x y, Read ((A E).code i) x ∧ Read (A.pure u (f i)) y ∧ edge r x y :=
  k.getEdge ⟨i,Tree.Eqv.refl _⟩

theorem functional (k : Read (enumerate A u f) r) : single r := by
  intro x y z h t
  obtain ⟨i,w⟩ := k.2 _ h
  obtain ⟨j,v⟩ := k.2 _ t
  obtain ⟨_,_,m,n,e⟩ := w.coords
  obtain ⟨_,_,s,g,d⟩ := v.coords
  obtain ⟨rfl,rfl⟩ := pair_eq e
  obtain ⟨rfl,rfl⟩ := pair_eq d
  have f : i = j := (A E).sep (m.matchAt s)
  cases f
  exact n.unique g

end Read
end Material
#print axioms Material.Indexing.read
#print axioms Material.Read.functional
