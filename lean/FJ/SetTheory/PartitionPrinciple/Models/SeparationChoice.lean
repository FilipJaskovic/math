import FJ.SetTheory.PartitionPrinciple.Models.SeparationGraphs
import FJ.SetTheory.PartitionPrinciple.Models.ModelWellorderedChoice

/-! Transfer choice on internal wellorders, including those unrelated
to the lists used to obtain the seed cover. -/

namespace ChoiceProofs
open Material (Language Pairing Sets)
variable {V : Type 2} [Language V]

namespace Listing
variable (d : Listing V)

open Material.Language Material.Sets
variable [Sets V] [Pairing V] {A B f g x y z I : Nat}

variable {l W : Nat}

theorem order (h : wellorders d.rel l W) : Material.OrderOn (d.tag W) (d.tag l) where
  antisymm x y a b c e := by
    obtain ⟨i,rfl⟩ := d.surj x
    obtain ⟨j,rfl⟩ := d.surj y
    exact congrArg d.tag (h.antisymm i j a b (d.edge_iff.mpr c) (d.edge_iff.mpr e))
  least X u z := by
    obtain ⟨i,rfl⟩ := d.surj X
    obtain ⟨x,a⟩ := z
    obtain ⟨j,rfl⟩ := d.surj x
    obtain ⟨k,b,c⟩ := h.least i (fun _ => u _) ⟨j,a⟩
    refine ⟨d.tag k,b,?_⟩
    intro y v
    obtain ⟨n,rfl⟩ := d.surj y
    exact d.edge_iff.mp (c n v)

theorem choiceWO (z : Material.ZF V) (ac : Material.ChoiceWO V) : ACWO d.rel := by
  intro I l f B order m h
  obtain ⟨_,u⟩ := d.maps_iff.mp m
  obtain ⟨Y,b⟩ := z.union (d.tag B)
  obtain ⟨C,rfl⟩ := d.surj Y
  let P i x := ∃ a, Material.edge (d.tag f) i a ∧ x ∈ a
  have dp : Material.Defined₂ P := fun i x =>
    .ex (.and (.edge (.param _) i.prev .last) (.mem x.prev .last))
  have total : ∀ i, i ∈ d.tag I → ∃ x, x ∈ d.tag C ∧ P i x := by
    intro i a
    obtain ⟨j,rfl⟩ := d.surj i
    obtain ⟨t,e⟩ := u.apply (x:=d.tag j) a
    obtain ⟨k,rfl⟩ := d.surj t
    obtain ⟨x,w⟩ := h j k a (d.edge_iff.mpr e)
    exact ⟨d.tag x,(b _).mpr ⟨_,u.dst e,w⟩,_,e,w⟩
  obtain ⟨g,t,k⟩ := ac _ _ (d.order order) (d.tag C) P dp total
  obtain ⟨r,s,q⟩ := Material.graph (d.tag I) (d.tag C) (p:=Material.edge g)
    (fun x y => .edge (.param _) x y) (fun _ _ e => ⟨t.src e,t.dst e⟩)
  obtain ⟨j,rfl⟩ := d.surj r
  refine ⟨j,C,d.maps_iff.mpr ⟨s,t.move (fun _ _ => (q ..).symm)⟩,?_⟩
  intro i A x a e
  obtain ⟨w,c,v⟩ := k _ _ ((q ..).mp (d.edge_iff.mp e))
  rw [u.val c (d.edge_iff.mp a)] at v
  exact v

end Listing
end ChoiceProofs
#print axioms ChoiceProofs.Listing.choiceWO
