import FJ.SetTheory.PartitionPrinciple.Cardinals.BlockBounds
import FJ.SetTheory.PartitionPrinciple.Cardinals.ChangeIndex

/-! The range of a prescribed assignment of summand sizes. A
witness is always equivalent to an indexed graph of the material model. -/
namespace Material.Cardinals
open Language Sets
noncomputable section
universe u
variable {V : Type u} [Language V] [Sets V] [Base V]


variable {X Y I J T B H A C M D N r : V} {K F G : V → V}

def Realizes (I : V) (F : V → V) (X : V) : Prop :=
  ∃ G : V → V, Fn G ∧ (∀ i, i ∈ I → G i ≈ₛ F i) ∧ total I G ≈ₛ X

theorem Realizes.graph : Realizes I F X ↔
    ∃ g, indexed I g ∧ (∀ i, i ∈ I → ev g i ≈ₛ F i) ∧ total I (ev g) ≈ₛ X := by
  constructor
  · rintro ⟨G,d,h,e⟩
    obtain ⟨g,k,w⟩ := toGraph I d
    have a (i : V) (m : i ∈ I) : ev g i = G i :=
      ((readGraph k i _).mp ((w ..).mpr ⟨m,rfl⟩)).2.symm
    exact ⟨g,k,fun i m => by rw [a _ m]; exact h _ m,
      by rw [totalEq (fnEv g) d a]; exact e⟩
  rintro ⟨g,_,k,e⟩
  exact ⟨ev g,fnEv g,k,e⟩

theorem Realizes.move (h : Realizes I F X) (e : X ≈ₛ Y) : Realizes I F Y := by
  obtain ⟨G,d,k,j⟩ := h
  exact ⟨G,d,k,j.trans e⟩

theorem Realizes.change (h : Realizes I F X) (k : ∀ i, i ∈ I → F i ≈ₛ G i) :
    Realizes I G X := by
  obtain ⟨L,d,m,e⟩ := h
  exact ⟨L,d,fun i u => (m _ u).trans (k _ u),e⟩

theorem pullRealization (h : Realizes J G X)
    (a : Injection (el I) (el J) r) (k : Onto (el J) r)
    (u : ∀ i, i ∈ I → G (ev r i) ≈ₛ F i) : Realizes I F X := by
  obtain ⟨L,d,m,e⟩ := h
  let U i := L (ev r i)
  have l : Fn U := fun i => d (fnEv r i)
  exact ⟨U,l,fun i t => (m _ (at_val a.toMaps t)).trans (u _ t),
    (reindex l d a k (fun _ _ => rfl)).trans e⟩

theorem moveIndex (u : I ≈ₛ J) : Realizes I (fun _ => A) X ↔ Realizes J (fun _ => A) X := by
  obtain ⟨_,_,p,q⟩ := u.bij
  obtain ⟨_,_,s,t⟩ := u.symm.bij
  exact ⟨fun h => pullRealization h s t (fun _ _ => .refl _),
    fun h => pullRealization h p q (fun _ _ => .refl _)⟩

theorem Realizes.plus (a : Realizes I F X) (b : Realizes J G Y) :
    Realizes (I ⊕ₛ J) (casesOn F G) (X ⊕ₛ Y) := by
  obtain ⟨D,d,h,u⟩ := a
  obtain ⟨E,e,k,v⟩ := b
  refine ⟨casesOn D E,fnCases d e,?_,(addTotals d e _ _).trans (u.plus v)⟩
  intro _ m
  rcases mem_plus.mp m with ⟨_,j,rfl⟩|⟨_,j,rfl⟩
  · rw [casesLeft,casesLeft]
    exact h _ j
  rw [casesRight,casesRight]
  exact k _ j

/-- The first two coordinates are fixed by the lower endpoint.
The wellordered parameter M measures all the available extra B-rows. -/
structure Spectrum (B H I : V) (F : V → V) (C M : V) : Prop where
  ord : WO M
  scale : ∀ {W}, Width H W → M ⊗ W ≼ M
  inside : M ⊗ H ≼ C
  bounds : ∀ {G : V → V}, Fn G → (∀ i, i ∈ I → G i ≈ₛ F i) →
    C ≼ total I G ∧ total I G ≼ C ⊕ₛ M ⊗ B
  attain : ∀ S, sub S M → Realizes I F (C ⊕ₛ S ⊗ B)

namespace Spectrum
variable (p : Spectrum B H I F C M)
include p

theorem between (g : Realizes I F X) : C ≼ X ∧ X ≼ C ⊕ₛ M ⊗ B := by
  obtain ⟨_,d,h,w⟩ := g
  have z := p.bounds d h
  exact ⟨z.1.trans w.fwd,w.bwd.trans z.2⟩

theorem realize (g : N ≼ M) : Realizes I F (C ⊕ₛ N ⊗ B) := by
  obtain ⟨_,s,h⟩ := asSubset g
  exact (p.attain _ s).move ((Same.refl _).plus (h.symm.prod (.refl _)))

theorem base : Realizes I F C := by
  have a := p.realize (zero_le M)
  rw [nil_prod] at a
  exact a.move (plus_nil C)

theorem replace (k : ∀ i, i ∈ I → F i ≈ₛ G i) (h : C ≈ₛ D) (u : M ≈ₛ N) :
    Spectrum B H I G D N := by
  refine ⟨p.ord.down u.bwd,fun m => (prodLe u.bwd (le_refl _)).trans ((p.scale m).trans u.fwd),
    (prodLe u.bwd (le_refl _)).trans (p.inside.trans h.fwd),?_,?_⟩
  · intro L d z
    obtain ⟨a,b⟩ := p.bounds d (fun i v => (z _ v).trans (k _ v).symm)
    exact ⟨h.bwd.trans a,b.trans (plusLe h.fwd (prodLe u.fwd (le_refl _)))⟩
  intro S s
  exact ((p.realize ((sub_le s).trans u.bwd)).change k).move (h.plus (.refl _))

end Spectrum

theorem rigid (B H I A : V) (s : ∀ G, Fn G → (∀ i, i ∈ I → G i ≈ₛ A) →
    total I G ≈ₛ I ⊗ A) : Spectrum B H I (fun _ => A) (I ⊗ A) nil := by
  refine ⟨wo_nil,fun _ => ?_,?_,?_,?_⟩
  · rw [nil_prod]; exact le_refl _
  · rw [nil_prod]; exact zero_le _
  · intro G d k
    exact ⟨(s G d k).bwd,(s G d k).fwd.trans (inlLe _ _)⟩
  intro S h
  rw [le_empty (sub_le h),nil_prod]
  exact ⟨_,fnConst A,fun _ _ => .refl _,by rw [const_total]; exact (plus_nil _).symm⟩

theorem woBlock (t : Basis B H) (A : V) (o : WO I) :
    Spectrum B H I (fun _ => A) (I ⊗ A) nil := by
  apply rigid
  intro G d h
  have s := totalSame o t.ac d (fnConst A) h
  rwa [const_total] at s

end
end Material.Cardinals
