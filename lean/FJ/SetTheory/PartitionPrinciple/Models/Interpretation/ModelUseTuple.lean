import FJ.SetTheory.PartitionPrinciple.Models.Interpretation.ModelReadTuple

/-! A quotient proof from the evaluated tuple alone. The first
two coordinates agree with the specified domain and relation on
the actual labels. -/
namespace Material
open SymmetricTree
open Language Sets
universe u
variable {V : Type u} [Language V] [Sets V]
open DiagramForcing
open ProductName
variable [Pairing V] {A : Dictionary} {E κ : Type 1}

variable {v : Values (κ → Prop) E} {d e a l : V}

theorem Tuple.codes (t : Tuple A v V) (p : Partition d e) (m : Indexing A E a l)
    (c : Tags A V) (s : Displays A (L κ) v.X (el d))
    (r : Entries A (L κ) (L κ) v.E e) (f : v.holds) : ∃ j, Codes d e j := by
  have q := r.quotient s p
  obtain ⟨h,y⟩ := t.parents
  have H := y.set
  rcases f.1 with b|⟨i,j⟩|⟨i,g,j⟩
  · obtain ⟨_,w⟩ := t.list
    exact s.old p m w b
  · obtain ⟨_,u⟩ := t.lowOut.graph
    obtain ⟨_,z⟩ := t.lowIn.graph
    obtain ⟨_,_,k⟩ := (u.injection q H i).compose (z.injection H s j)
      (a:=power d) (b:=d) (fun _ z => p.typed z) (fun _ z => z)
    exact p.byRows k
  obtain ⟨o,y'⟩ := t.outer
  have O := y'.set
  obtain ⟨_,u⟩ := t.highOut.graph
  obtain ⟨_,z⟩ := t.highIn.graph
  obtain ⟨_,w⟩ := t.room.graph
  obtain ⟨_,arg⟩ := c.1
  obtain ⟨_,left⟩ := c.2 .lo
  obtain ⟨_,right⟩ := c.2 .hi
  obtain ⟨_,j'⟩ := unwrap (z.injection (O.doubled arg left right) s j)
  obtain ⟨_,x,x'⟩ := Pairing.merge h o
  obtain ⟨_,back⟩ := two x x' (H.disjoint O f.2) (differentTags left right)
    (w.injection H O g) j'
  obtain ⟨_,_,result⟩ := (u.injection q (H.union O) i).compose back
    (a:=power d) (b:=d) (fun _ z => p.typed z) (fun _ z => z)
  exact p.byRows result

end Material
#print axioms Material.Tuple.codes
