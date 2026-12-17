import FJ.SetTheory.PartitionPrinciple.Cardinals.Endpoint

/-! Theorem 15.4. The bounds describe the entire interval. Its
strictly positive increments are ordered by their wellordered sizes. -/
namespace Material.Cardinals
open Language Sets
noncomputable section
universe u
variable {V : Type u} [Language V] [Sets V] [Base V]


variable {A B H W X Y I C M N T a b c d e f : V} {F G P D E : V → V}

namespace Spectrum
variable (s : Spectrum B H I F C M) (t : Basis B H)

include s t
theorem interval : Realizes I F X ↔ C ≼ X ∧ X ≼ C ⊕ₛ M ⊗ B := by
  refine ⟨s.between,?_⟩
  rintro ⟨u,v⟩
  obtain ⟨_,_,_,p⟩ := t.profile C
  obtain ⟨_,m⟩ := width t.seed H
  rcases s.classify t p m u v with h|⟨_,_,_,r,_,w⟩
  · exact s.base.move h.symm
  exact (s.realize r).move w.symm

theorem list (m : Width H W) (q : Copies C B c) :
    Realizes I F X ↔ X ≈ₛ C ∨
      ∃ N, WO N ∧ W ≼ N ∧ N ≼ M ∧ ¬ N ≼ c ∧ X ≈ₛ C ⊕ₛ N ⊗ B := by
  obtain ⟨_,_,_,p⟩ := t.profile C
  constructor
  · intro h
    have y := s.between h
    exact s.classify t (p.replace (.refl _) (.refl _) (p.top.unique q)) m y.1 y.2
  rintro (h|⟨_,_,_,r,_,w⟩)
  · exact s.base.move h.symm
  exact (s.realize r).move w.symm

theorem unique (q : Copies C B c) :
    (∀ X Y, Realizes I F X → Realizes I F Y → X ≈ₛ Y) ↔ M ≼ c := by
  obtain ⟨_,_,_,p⟩ := t.profile C
  constructor
  · intro h
    have j := h _ _ (s.realize (le_refl M)) s.base
    exact (inrLe _ _).trans ((s.endpoint t p).top.mono q j.fwd)
  intro k X Y u v
  have d := k.trans (q.unique p.top).fwd
  have a := (plusLe (le_refl C) (prodLe d (le_refl _))).trans (p.absorbTop t)
  exact ⟨(s.between u).2.trans (a.trans (s.between v).1),
    (s.between v).2.trans (a.trans (s.between u).1)⟩

theorem ordered (m : Width H W) (p : Profile B H C a b c)
    (o : WO N) (lo : W ≼ N) (hi : N ≼ M) (g : ¬N ≼ c)
    (o' : WO T) (lo' : W ≼ T) (hi' : T ≼ M) (g' : ¬T ≼ c) :
    (C ⊕ₛ N ⊗ B ≼ C ⊕ₛ T ⊗ B ↔ N ≼ T) ∧ ¬ C ⊕ₛ N ⊗ B ≼ C := by
  have u := s.parameters t p m o lo hi g
  have v := s.parameters t p m o' lo' hi' g'
  exact ⟨⟨fun i => u.top.mono v.top i,fun j => plusLe (le_refl _) (prodLe j (le_refl _))⟩,
    fun j => g (u.top.mono p.top j)⟩

/-- The two invariant coordinates depend only on the row sizes. -/
theorem firstTwo (p : Profile B H X a b c) (q : Profile B H Y d e f)
    (u : Realizes I F X) (v : Realizes I F Y) : a ≈ₛ d ∧ b ≈ₛ e := by
  obtain ⟨_,_,_,z⟩ := t.profile C
  have i := s.coordinates t z p (s.between u).1 (s.between u).2
  have j := s.coordinates t z q (s.between v).1 (s.between v).2
  exact ⟨i.1.symm.trans j.1,i.2.1.symm.trans j.2.1⟩

end Spectrum

/-- The lower endpoint C and the parameter set M are literally the
two tagged sums in the statement of Theorem 15.4. -/
theorem prescribed (t : Basis B H) (u : LargeFibre B H)
    (l : Prescription H I F T P G D E)
    (m : Width H W) (q : Copies (lower T I P G) B c) :
    let C := lower T I P G
    let M := capacity T D E
    WO M ∧ M ⊗ H ≼ C ∧
    (∀ X, Realizes I F X ↔ C ≼ X ∧ X ≼ C ⊕ₛ M ⊗ B) ∧
    (∀ X, Realizes I F X ↔ X ≈ₛ C ∨
      ∃ N, WO N ∧ W ≼ N ∧ N ≼ M ∧ ¬ N ≼ c ∧ X ≈ₛ C ⊕ₛ N ⊗ B) ∧
    ((∀ X Y, Realizes I F X → Realizes I F Y → X ≈ₛ Y) ↔ M ≼ c) := by
  have s := l.spectrum t u
  exact ⟨s.ord,s.inside,fun _ => s.interval t,fun _ => s.list t m q,s.unique t q⟩

theorem allPrescriptions (t : Basis B H) (u : LargeFibre B H) (I : V) (g : Fn F) :
    ∃ C M, Spectrum B H I F C M := by
  obtain ⟨_,_,_,_,_,q,_⟩ := grouping t I g
  exact ⟨_,_,q.spectrum t u⟩

end
end Material.Cardinals
