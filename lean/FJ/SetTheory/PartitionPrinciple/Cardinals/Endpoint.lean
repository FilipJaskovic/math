import FJ.SetTheory.PartitionPrinciple.Cardinals.Grouping
import FJ.SetTheory.PartitionPrinciple.Cardinals.Multiplication

/-! Computing the profile of a sum with extra B-rows. This also
covers the case of an empty parameter set. -/
namespace Material.Cardinals
open Language Sets
noncomputable section
universe u
variable {V : Type u} [Language V] [Sets V] [Base V]


variable {A B H W X Y I C M N a b c d e f : V} {F : V → V}

theorem Profile.rename (p : Profile B H X a b c)
    (u : X ≈ₛ Y) (v : a ≈ₛ d) (k : b ≈ₛ e) (l : c ≈ₛ f) :
    Profile B H Y d e f := (p.move u).replace v k l

theorem addedCopies (t : Basis B H) (p : Profile B H C a b c) (m : Width H W)
    (o : WO M) (u : M ⊗ W ≼ M) (h : M ≼ b) :
    Profile B H (C ⊕ₛ M ⊗ B) a b (c ⊕ₛ M) := by
  obtain ⟨_,i⟩ := t.hm m
  have k : M ⊗ W ≈ₛ M := ⟨u,coord₁ i⟩
  obtain ⟨d,e,f,q⟩ := t.profile (M ⊗ B)
  have w := q.width.unique ((boundProd (woWidth o) (t.widthB m)).replace k)
  have z := q.top.unique ((factorWidth (t.widthB m) (t.mb m) t.hasB o).replace k)
  have g := w.fwd.trans h
  have j : a ⊕ₛ d ≼ a := by
    obtain ⟨_,v⟩ := t.has
    apply p.width.bound (p.width.wo.plus q.width.wo)
    exact (plusLe p.width.le (g.trans (coord₁ v))).trans (p.absorbMid t)
  exact (p.plus q t).replace ⟨j,inlLe _ _⟩
    ((p.mid.doubles t.dh).absorb ((q.mid_le t).trans g)) ((Same.refl c).plus z)

namespace Spectrum
variable (s : Spectrum B H I F C M) (t : Basis B H) (p : Profile B H C a b c)
include s
theorem capacityBound (q : Copies C H b) : M ≼ b := q.bound s.ord s.inside

include t p
theorem endpoint : Profile B H (C ⊕ₛ M ⊗ B) a b (c ⊕ₛ M) := by
  obtain ⟨_,m⟩ := width t.seed H
  exact addedCopies t p m s.ord (s.scale m) (s.capacityBound p.mid)

theorem coordinates (q : Profile B H X d e f) (u : C ≼ X) (v : X ≼ C ⊕ₛ M ⊗ B) :
    a ≈ₛ d ∧ b ≈ₛ e ∧ c ≼ f ∧ f ≼ c ⊕ₛ M := by
  obtain ⟨i,j,k⟩ := (p.compare q).mp u
  obtain ⟨l,r,w⟩ := (q.compare (s.endpoint t p)).mp v
  exact ⟨⟨i,l⟩,⟨j,r⟩,k,w⟩

theorem parameters (m : Width H W) (o : WO N) (lo : W ≼ N) (hi : N ≼ M) (g : ¬ N ≼ c) :
    Profile B H (C ⊕ₛ N ⊗ B) a b N := by
  have k := (p.top.wo.compare o).resolve_right g
  have r := addedCopies t p m o (t.scale m o lo) (hi.trans (s.capacityBound p.mid))
  exact r.replace (.refl _) (.refl _)
    ⟨(t.double m o lo).add k (le_refl _),inrLe _ _⟩

theorem classify (m : Width H W) (u : C ≼ X) (v : X ≼ C ⊕ₛ M ⊗ B) :
    X ≈ₛ C ∨ ∃ N, WO N ∧ W ≼ N ∧ N ≼ M ∧ ¬ N ≼ c ∧ X ≈ₛ C ⊕ₛ N ⊗ B := by
  obtain ⟨d,e,f,q⟩ := t.profile X
  obtain ⟨i,j,k,l⟩ := s.coordinates t p q u v
  by_cases g : f ≼ c
  · exact .inl ⟨(q.compare p).mpr ⟨i.bwd,j.bwd,g⟩,u⟩
  have h : Inh f := Classical.byContradiction fun n => g (by rw [no_mem n]; exact zero_le _)
  have a := q.top.atLeast m.wo (t.mb m) h
  have z : ¬ M ≼ c := fun w => g (l.trans ((p.top.doubles t.db).absorb w).fwd)
  have y := (p.top.wo.compare s.ord).resolve_right z
  have r : Doubles M := by
    obtain ⟨_,w⟩ := t.hm m
    exact ((t.dm m).prod _).move ⟨s.scale m,coord₁ w⟩
  have b := l.trans (r.add y (le_refl _))
  exact .inr ⟨f,q.top.wo,a,b,g,(q.same (s.parameters t p m q.top.wo a b g)).mpr
    ⟨i.symm,j.symm,.refl _⟩⟩

end Spectrum

end
end Material.Cardinals
