import ComparatorChallenges.PartitionPrinciple.Cardinals
import ComparatorChallenges.PartitionPrinciple.Arithmetic

/-!
A and B hold together with the interval theorem and the conclusions
about powers. There is no ground arithmetic premise on the first
statement. The second statement also identifies the common width W.
-/
namespace Material.Cardinals
open Language Sets
noncomputable section
universe u
variable {V : Type u} [Language V] [Sets V] [Base V]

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

structure OnPower (K H W o : V) : Prop where
  subset : sub H (power K)
  naturals : Omega o
  countable : functions o H ≈ₛ H
  partition : BadPartition (power K) H
  gap : ∀ I, WO I → ¬power K ≼ I ⊗ H
  classification : Classification (power K) H W

-- One fixed projection realizes the fibre and section claims.
def HasSection (B r R : V) : Prop :=
  ∃ g, sub g (R ⊗ B) ∧ Maps (el R) (el B) g ∧
    ∀ y, y ∈ R → edge r (ev g y) y

def ParentBound (B H r : V) : Prop :=
  ∀ ⦃A D : V⦄, WO A → sub D B → D ≼ A ⊗ H → WO (image D (ev r))

def BoundedParents (B H r : V) : Prop :=
  ∀ A, WO A → ∀ D, sub D (A ⊗ H) → ∀ g, Maps (el D) (el B) g →
    WO (image (image D (ev g)) (ev r))

structure ProjectionLaws (B H r : V) : Prop where
  graph : sub r (B ⊗ H)
  projects : Projects B H r
  unordered : ¬WO H
  fibres : ∀ y, y ∈ H → ¬WO (row B (ev r) y)
  smallImages : ParentBound B H r
  bounded : BoundedParents B H r
  sections : ∀ R, sub R H → (HasSection B r R ↔ WO R)

structure MainConclusions (o K W Y : V) : Prop where
  first : FirstUncountable o K
  witness : OnPower K Y W o
  projection : ∃ r, ProjectionLaws (power K) Y r
  streams : functions o (power K) ≈ₛ power K
  powers : PowerLaws (power K) Y K

structure TheoremsAB (o K W Y : V) : Prop extends MainConclusions o K W Y where
  second : NextOrdinal K W

end
end Material.Cardinals

namespace CountableGround.Closure
universe v

def Bound (M : Type _) (Y : Type v) := ∃ d : Y → M, Function.Injective d

end CountableGround.Closure

namespace ChoiceProofs
open CountableGround Material.Cardinals DiagramStage.Construction

theorem mainTheorems :
    ∃ (V : Type 2) (_l : Material.Language V) (_s : Material.Sets V)
      (_p : Material.Pairing V) (_z : Base V),
      Closure.Bound Nat V ∧ WellFounded (fun x y : V => x ∈ y) ∧ Material.ZF V ∧
      Material.PP V ∧ ¬Material.FB V ∧ Material.ChoiceWO V ∧ MemberChoice V ∧
      ∃ o K W H : V, MainConclusions o K W H := by
  sorry

theorem theoremsAB [GroundCH] (g : GroundCH.next) :
    ∃ (V : Type 2) (_l : Material.Language V) (_s : Material.Sets V)
      (_p : Material.Pairing V) (_z : Base V),
      Closure.Bound Nat V ∧ WellFounded (fun x y : V => x ∈ y) ∧ Material.ZF V ∧
      Material.PP V ∧ ¬Material.FB V ∧ Material.ChoiceWO V ∧ MemberChoice V ∧
      ∃ o K W H : V, TheoremsAB o K W H := by
  sorry

end ChoiceProofs
