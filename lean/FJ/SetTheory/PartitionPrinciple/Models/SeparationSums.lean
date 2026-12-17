import FJ.SetTheory.PartitionPrinciple.Models.SeparationGraphs

/-! Transfer tagged sums, including their indexing families. -/

namespace ChoiceProofs
open Material (Language Pairing Sets)
variable {V : Type 2} [Language V]

namespace Listing
variable (d : Listing V)

open Material.Language Material.Sets
variable [Sets V] [Pairing V] {A B f g x y z I : Nat}


theorem family (h : Material.indexed (d.tag I) (d.tag f)) :
    ∃ B, maps d.rel f I B := by
  obtain ⟨b,s,k⟩ := h
  obtain ⟨j,rfl⟩ := d.surj b
  exact ⟨j,d.maps_iff.mpr ⟨s,k⟩⟩

theorem sum_entry (I f z : Nat) :
    (∃ i t b, i ∈ d.tag I ∧ Material.edge (d.tag f) i t ∧ b ∈ t ∧ d.tag z = pair i b) ↔
    ∃ i t b, d.rel i I ∧ edge d.rel f i t ∧ d.rel b t ∧ ordered d.rel z i b := by
  constructor
  · rintro ⟨i,t,b,r,s,u,v⟩
    obtain ⟨j,rfl⟩ := d.surj i
    obtain ⟨k,rfl⟩ := d.surj t
    obtain ⟨m,rfl⟩ := d.surj b
    exact ⟨j,k,m,r,d.edge_iff.mpr s,u,d.ordered_iff.mpr v⟩
  exact fun ⟨_,_,_,r,s,u,v⟩ => ⟨_,_,_,r,d.edge_iff.mp s,u,d.ordered_iff.mp v⟩

theorem tagged (h : Material.sumOf (d.tag I) (d.tag f) (d.tag A)) :
    sum d.rel I f A :=
  fun z => (h (d.tag z)).trans (d.sum_entry I f z)

theorem readSum (h : sum d.rel I f A) :
    Material.sumOf (d.tag I) (d.tag f) (d.tag A) := by
  intro z
  obtain ⟨k,rfl⟩ := d.surj z
  exact (h k).trans (d.sum_entry I f k).symm

theorem unique (h : Material.FB V) : FB d.rel := by
  rintro I f g X Y ⟨B,s⟩ ⟨C,t⟩ r a b
  obtain ⟨u,v⟩ := d.maps_iff.mp s
  refine d.eqsize_iff.mpr (h _ _ _ _ _ ⟨_,u,v⟩ ⟨_,d.maps_iff.mp t⟩ ?_
    (d.readSum a) (d.readSum b))
  intro i x y l k
  obtain ⟨j,rfl⟩ := d.surj i
  obtain ⟨p,rfl⟩ := d.surj x
  obtain ⟨q,rfl⟩ := d.surj y
  exact d.eqsize_iff.mp (r j p q (v.src l) (d.edge_iff.mpr l) (d.edge_iff.mpr k))

theorem failure (h : ¬Material.FB V) : ¬FB d.rel := by
  intro l
  apply h
  intro J u v X Y s t r a b
  obtain ⟨i,rfl⟩ := d.surj J
  obtain ⟨j,rfl⟩ := d.surj u
  obtain ⟨k,rfl⟩ := d.surj v
  obtain ⟨m,rfl⟩ := d.surj X
  obtain ⟨n,rfl⟩ := d.surj Y
  apply d.eqsize_iff.mp
  exact l i j k m n (d.family s) (d.family t)
    (fun _ _ _ _ p q => d.eqsize_iff.mpr (r _ _ _ (d.edge_iff.mp p) (d.edge_iff.mp q)))
    (d.tagged a) (d.tagged b)
end Listing
end ChoiceProofs
#print axioms ChoiceProofs.Listing.failure
