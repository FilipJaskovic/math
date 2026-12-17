import FJ.SetTheory.PartitionPrinciple.Models.SeparationSums
import FJ.SetTheory.PartitionPrinciple.Models.SeparationChoice
import FJ.SetTheory.PartitionPrinciple.Models.ModelTagBound

/-! Transport the projection and both non-embedding statements
to the pure membership language. -/

namespace ChoiceProofs
open Material (Language Pairing Sets)
variable {V : Type 2} [Language V]

namespace Listing
variable (d : Listing V)

open Material.Language Material.Sets
variable [Sets V] [Pairing V] {A B f g x y z I : Nat}


theorem product_iff {P : Nat} :
    (∀ z, d.rel z P ↔ ∃ x y, d.rel x A ∧ d.rel y B ∧ ordered d.rel z x y) ↔
    d.tag P = prod (d.tag A) (d.tag B) := by
  have elem (z : Nat) : d.tag z ∈ prod (d.tag A) (d.tag B) ↔
      ∃ x y, d.rel x A ∧ d.rel y B ∧ ordered d.rel z x y := by
    rw [prod_mem]
    constructor
    · rintro ⟨x,y,a,b,e⟩
      obtain ⟨u,rfl⟩ := d.surj x
      obtain ⟨v,rfl⟩ := d.surj y
      exact ⟨u,v,a,b,d.ordered_iff.mpr e⟩
    exact fun ⟨_,_,a,b,e⟩ => ⟨_,_,a,b,d.ordered_iff.mp e⟩
  constructor
  · intro h
    apply Sets.ext
    intro t
    obtain ⟨i,rfl⟩ := d.surj t
    exact (h i).trans (elem i).symm
  intro h z
  unfold rel
  rw [h]
  exact elem z

theorem noTags (pp : Material.PP V) (ac : Material.ChoiceWO V)
    (h : Material.BadPartition (d.tag A) (d.tag B)) : NoTags d.rel A B := by
  rintro W l P o b ⟨g,u,v⟩
  apply h.noTags pp ac (d.order o)
  rw [← d.product_iff.mp b]
  obtain ⟨w,n⟩ := d.maps_iff.mp u
  exact ⟨_,w,⟨n,d.inj_iff.mp v⟩⟩

theorem witness (pp : Material.PP V) (ac : Material.ChoiceWO V)
    (h : ∃ B H : V, Material.BadPartition B H) : Witness d.rel := by
  obtain ⟨X,Y,bad⟩ := h
  obtain ⟨i,rfl⟩ := d.surj X
  obtain ⟨j,rfl⟩ := d.surj Y
  have tags := d.noTags pp ac bad
  obtain ⟨k,⟨r,s,m,t,c⟩,l⟩ := bad
  obtain ⟨f,rfl⟩ := d.surj r
  obtain ⟨p,g⟩ := d.surj (prod (d.tag j) (d.tag j))
  rw [← g] at k l
  refine ⟨i,j,p,f,d.product_iff.mpr g,d.eqsize_iff.mpr k,d.maps_iff.mpr ⟨s,m⟩,
    d.onto_iff.mpr t,?_,?_,tags⟩
  · intro x v
    obtain ⟨U,b,e⟩ := c (d.tag x) v
    obtain ⟨u,rfl⟩ := d.surj U
    exact ⟨u,fun y => (b (d.tag y)).trans d.edge_iff.symm,d.eqsize_iff.mpr e⟩
  rintro ⟨a,u,v⟩
  obtain ⟨w,n⟩ := d.maps_iff.mp u
  exact l ⟨_,w,⟨n,d.inj_iff.mp v⟩⟩

end Listing
end ChoiceProofs
#print axioms ChoiceProofs.Listing.witness
