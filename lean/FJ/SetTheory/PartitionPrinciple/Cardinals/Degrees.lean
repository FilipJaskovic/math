import FJ.SetTheory.PartitionPrinciple.Cardinals.NormalForm

/-! Proposition 15.1, comparison after multiplication by a wellordered
set. One, H and B give precisely the three nonempty degrees. -/
namespace Material.Cardinals
open Language Sets
noncomputable section
universe u
variable {V : Type u} [Language V] [Sets V] [Base V]


variable {X Y Z B H : V}

def Below (X Y : V) := ∃ J, WO J ∧ X ≼ J ⊗ Y

def EqualDegree (X Y : V) := Below X Y ∧ Below Y X

theorem belowOfLe (u : X ≼ Y) : Below X Y :=
  ⟨_,wo_one,u.trans (one_prod _).bwd⟩

theorem Below.trans (l : Below X Y) (r : Below Y Z) : Below X Z := by
  obtain ⟨I,a,p⟩ := l
  obtain ⟨J,b,q⟩ := r
  exact ⟨_,a.prod b,p.trans ((prodLe (le_refl _) q).trans (assoc _ _ _).bwd)⟩

theorem Below.ofRight (l : Below X Y) (r : Y ≼ Z) : Below X Z :=
  l.trans (belowOfLe r)

theorem belowOne (X : V) : Below X one ↔ WO X := by
  constructor
  · rintro ⟨I,m,h⟩
    exact (m.prod wo_one).down h
  exact fun w => ⟨_,w,coord₁ (mem_one.mpr rfl)⟩

namespace Basis
variable (t : Basis B H)
include t

theorem belowH (X : V) : Below X H ↔ ¬ B ≼ X := by
  constructor
  · rintro ⟨I,m,h⟩ b
    exact t.gap m (b.trans h)
  intro n
  obtain ⟨a,b,c,p⟩ := t.present X
  have z : ¬Inh c := by
    rintro ⟨i,m⟩
    exact n ((coord₂ m).trans ((inrLe _ _).trans p.reorder.bwd))
  have l := p.reorder.fwd
  rw [no_mem z,nil_prod] at l
  obtain ⟨_,h⟩ := t.has
  exact ⟨_,p.ord.plus p.mid,(l.trans (plus_nil _).fwd).trans
    ((plusLe (coord₁ h) (le_refl _)).trans (timesPlus a b H).bwd)⟩

theorem degreeComparison (y : Inh Y) :
    Below X Y ↔ (¬ WO X → ¬ WO Y) ∧ (B ≼ X → B ≼ Y) := by
  constructor
  · rintro ⟨I,m,l⟩
    refine ⟨fun n w => n ((m.prod w).down l),fun u => ?_⟩
    apply Classical.byContradiction
    exact fun k => (t.belowH X).mp ((show Below X Y from ⟨I,m,l⟩).trans
      ((t.belowH Y).mpr k)) u
  rintro ⟨a,b⟩
  by_cases w : WO X
  · obtain ⟨_,v⟩ := y
    exact ⟨_,w,coord₁ v⟩
  by_cases g : B ≼ X
  · exact (show Below X B from seedBound t.pp t.seed X).ofRight (b g)
  exact ((t.belowH X).mpr g).ofRight (t.contains (a w))

theorem degrees :
    Below one H ∧ Below H B ∧ ¬Below H one ∧ ¬Below B H ∧
    ∀ X, Inh X → EqualDegree X one ∨ EqualDegree X H ∨ EqualDegree X B := by
  obtain ⟨_,k⟩ := t.has
  refine ⟨belowOfLe (one_le k),belowOfLe t.hb,fun g => t.nw ((belowOne _).mp g),
    fun g => (t.belowH B).mp g (le_refl _),?_⟩
  rintro X ⟨_,u⟩
  by_cases w : WO X
  · exact .inl ⟨(belowOne _).mpr w,belowOfLe (one_le u)⟩
  by_cases v : B ≼ X
  · exact .inr (.inr ⟨seedBound t.pp t.seed X,belowOfLe v⟩)
  exact .inr (.inl ⟨(t.belowH X).mpr v,belowOfLe (t.contains w)⟩)

end Basis

end
end Material.Cardinals
