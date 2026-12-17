import FJ.SetTheory.PartitionPrinciple.Models.SeparationZF

/-! A graph contains exactly Kuratowski pairs, with the specified
domain and with its image in the specified codomain. -/

namespace ChoiceProofs
open Material (Language Pairing Sets)
variable {V : Type 2} [Language V]

namespace Listing
variable (d : Listing V)

open Material.Language Material.Sets
variable [Sets V] [Pairing V] {A B f g x y z I : Nat}

theorem unordered_iff : unordered d.rel z x y ↔ d.tag z = Pairing.two (d.tag x) (d.tag y) := by
  constructor
  · intro h
    apply Sets.ext
    intro t
    obtain ⟨i,rfl⟩ := d.surj t
    rw [Pairing.mem]
    exact (h i).trans (or_congr ⟨congrArg _,fun e => d.inj e⟩ ⟨congrArg _,fun e => d.inj e⟩)
  intro h t
  unfold rel
  rw [h,Pairing.mem]
  exact or_congr ⟨fun e => d.inj e,congrArg _⟩ ⟨fun e => d.inj e,congrArg _⟩

theorem ordered_iff : ordered d.rel z x y ↔ d.tag z = pair (d.tag x) (d.tag y) := by
  rw [Pairing.eq]
  constructor
  · intro h
    apply Sets.ext
    intro t
    obtain ⟨i,rfl⟩ := d.surj t
    rw [Pairing.mem]
    exact (h i).trans (or_congr (d.unordered_iff) (d.unordered_iff))
  intro h t
  unfold rel
  rw [h,Pairing.mem]
  exact or_congr d.unordered_iff.symm d.unordered_iff.symm

theorem edge_iff : edge d.rel f x y ↔ Material.edge (d.tag f) (d.tag x) (d.tag y) := by
  constructor
  · rintro ⟨z,p,k⟩
    unfold Material.edge
    rw [← d.ordered_iff.mp k]
    exact p
  intro h
  obtain ⟨i,t⟩ := d.surj (pair (d.tag x) (d.tag y))
  exact ⟨i,show d.tag i ∈ d.tag f by rw [t]; exact h,d.ordered_iff.mpr t⟩

theorem maps_iff : maps d.rel f A B ↔
    Material.sub (d.tag f) (prod (d.tag A) (d.tag B)) ∧
    Material.Maps (Material.el (d.tag A)) (Material.el (d.tag B)) (d.tag f) := by
  constructor
  · rintro ⟨p,a,t⟩
    have s : Material.sub (d.tag f) (prod (d.tag A) (d.tag B)) := by
      intro u l
      obtain ⟨i,rfl⟩ := d.surj u
      obtain ⟨j,k,r,v,w⟩ := p i l
      exact prod_mem.mpr ⟨_,_,r,v,d.ordered_iff.mp w⟩
    refine ⟨s,⟨?_,fun _ _ k => (Material.product.mp (s _ k)).2,?_⟩⟩
    · intro u
      obtain ⟨i,rfl⟩ := d.surj u
      constructor
      · intro q
        obtain ⟨j,g⟩ := a i q
        exact ⟨_,d.edge_iff.mp g⟩
      exact fun ⟨_,k⟩ => (Material.product.mp (s _ k)).1
    intro u v w l k
    obtain ⟨i,rfl⟩ := d.surj u
    obtain ⟨j,rfl⟩ := d.surj v
    obtain ⟨r,rfl⟩ := d.surj w
    exact congrArg _ (t i j r (d.edge_iff.mpr l) (d.edge_iff.mpr k))
  rintro ⟨s,m⟩
  refine ⟨?_,?_,fun _ _ _ l k => d.inj (m.val (d.edge_iff.mp l) (d.edge_iff.mp k))⟩
  · intro u l
    obtain ⟨v,w,a,b,h⟩ := prod_mem.mp (s (d.tag u) l)
    obtain ⟨j,rfl⟩ := d.surj v
    obtain ⟨k,rfl⟩ := d.surj w
    exact ⟨j,k,a,b,d.ordered_iff.mpr h⟩
  intro i l
  obtain ⟨u,t⟩ := m.apply (x:=d.tag i) l
  obtain ⟨j,rfl⟩ := d.surj u
  exact ⟨j,d.edge_iff.mpr t⟩

theorem inj_iff : injective d.rel f ↔ Material.distinct (d.tag f) := by
  constructor
  · intro h u v w l k
    obtain ⟨i,rfl⟩ := d.surj u
    obtain ⟨j,rfl⟩ := d.surj v
    obtain ⟨r,rfl⟩ := d.surj w
    exact congrArg _ (h i j r (d.edge_iff.mpr l) (d.edge_iff.mpr k))
  exact fun h _ _ _ l k => d.inj (h _ _ _ (d.edge_iff.mp l) (d.edge_iff.mp k))

theorem onto_iff : onto d.rel f B ↔ Material.Onto (Material.el (d.tag B)) (d.tag f) := by
  constructor
  · intro h u l
    obtain ⟨j,rfl⟩ := d.surj u
    obtain ⟨i,t⟩ := h j l
    exact ⟨_,d.edge_iff.mp t⟩
  intro h i l
  obtain ⟨u,t⟩ := h (d.tag i) l
  obtain ⟨j,rfl⟩ := d.surj u
  exact ⟨j,d.edge_iff.mpr t⟩

theorem eqsize_iff : equinumerous d.rel A B ↔ Material.bijects (d.tag A) (d.tag B) := by
  constructor
  · rintro ⟨f,l,k,v⟩
    obtain ⟨s,t⟩ := d.maps_iff.mp l
    exact ⟨_,s,⟨t,d.inj_iff.mp k⟩,d.onto_iff.mp v⟩
  rintro ⟨f,s,k,v⟩
  obtain ⟨i,rfl⟩ := d.surj f
  exact ⟨i,d.maps_iff.mpr ⟨s,k.toMaps⟩,d.inj_iff.mpr k.separates,d.onto_iff.mpr v⟩

theorem pp (h : Material.PP V) : PP d.rel := by
  rintro i j ⟨f,l,k⟩
  obtain ⟨s,t⟩ := d.maps_iff.mp l
  obtain ⟨g,r,w⟩ := h _ _ ⟨_,s,t,d.onto_iff.mp k⟩
  obtain ⟨a,rfl⟩ := d.surj g
  exact ⟨a,d.maps_iff.mpr ⟨r,w.toMaps⟩,d.inj_iff.mpr w.separates⟩
end Listing
end ChoiceProofs
#print axioms ChoiceProofs.Listing.pp
