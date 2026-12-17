import FJ.SetTheory.PartitionPrinciple.Cardinals.Chains
import FJ.SetTheory.PartitionPrinciple.Cardinals.Degrees

/-! The four assertions of §15 in a common material universe. All
occurrences of comparison, equipotence and wellorderability refer to
relations in that universe. A graph is used for the given assignment. -/
namespace Material.Cardinals
open Language Sets
noncomputable section
universe u
variable {V : Type u} [Language V] [Sets V] [Base V]


variable {B H I C M W c : V} {F : V → V}

/-- The two descriptions of the spectrum, the strict order on its
noninitial terms, and the uniqueness criterion (Theorem 15.4). -/
structure SumInterval (B H W I : V) (F : V → V) (C M c : V) : Prop where
  ord : WO M
  inside : M ⊗ H ≼ C
  top : Copies C B c
  interval : ∀ X, Realizes I F X ↔ C ≼ X ∧ X ≼ C ⊕ₛ M ⊗ B
  list : ∀ X, Realizes I F X ↔ X ≈ₛ C ∨
    ∃ N, WO N ∧ W ≼ N ∧ N ≼ M ∧ ¬ N ≼ c ∧ X ≈ₛ C ⊕ₛ N ⊗ B
  ordered : ∀ N T, WO N → W ≼ N → N ≼ M → ¬N ≼ c → WO T → W ≼ T → T ≼ M → ¬T ≼ c →
    (C ⊕ₛ N ⊗ B ≼ C ⊕ₛ T ⊗ B ↔ N ≼ T) ∧ ¬ C ⊕ₛ N ⊗ B ≼ C
  unique : (∀ X Y, Realizes I F X → Realizes I F Y → X ≈ₛ Y) ↔ M ≼ c

theorem Spectrum.sumInterval (s : Spectrum B H I F C M)
    (t : Basis B H) (m : Width H W) (q : Copies C B c) :
    SumInterval B H W I F C M c := by
  obtain ⟨_,_,_,p⟩ := t.profile C
  have u := p.replace (.refl _) (.refl _) (p.top.unique q)
  exact ⟨s.ord,s.inside,q,fun _ => s.interval t,fun _ => s.list t m q,
    fun _ _ => s.ordered t m u,s.unique t q⟩

structure Classification (B H W : V) : Prop where
  parents : Width H W
  children : Width B W
  normalForm : ∀ X, ∃ a b c, Profile B H X a b c
  compare : ∀ {X Y a b c d e f}, Profile B H X a b c → Profile B H Y d e f →
    (X ≼ Y ↔ a ≼ d ∧ b ≼ e ∧ c ≼ f)
  degrees : Below one H ∧ Below H B ∧ ¬Below H one ∧ ¬Below B H ∧
    ∀ X, Inh X → EqualDegree X one ∨ EqualDegree X H ∨ EqualDegree X B
  paired : ∀ {X Y a b c d e f}, Profile B H X a b c → Profile B H Y d e f →
    (Paired X Y ↔ a ≈ₛ d ∧ b ≈ₛ e)
  chains : ∀ I l, OrderOn I l → ∃ J g, Chain I l J H g
  assignments : ∀ I g, indexed I g → ∃ T P A D E c,
    Prescription H I (ev g) T P A D E ∧ T = image I P ∧
    (∀ i j, i ∈ I → j ∈ I → (P i = P j ↔ ev g i ≈ₛ ev g j)) ∧
    (∀ v, v ∈ T → ∃ a b c, Profile B H (A v) a b c ∧ A v = normal H B a b c) ∧
    SumInterval B H W I (ev g) (lower T I P A) (capacity T D E) c

theorem classify (t : Basis B H) (h : LargeFibre B H) (w : Width H W) :
    Classification B H W := by
  refine ⟨w,t.widthB w,t.profile,Profile.compare,t.degrees,pairTest t h,
    fun _ _ => longChains t,?_⟩
  intro I g _
  obtain ⟨T,P,A,D,E,l,a,b,j⟩ := grouping t I (fnEv g)
  obtain ⟨_,_,_,p⟩ := t.profile (lower T I P A)
  exact ⟨T,P,A,D,E,_,l,a,b,j,(l.spectrum t h).sumInterval t w p.top⟩

end
end Material.Cardinals
