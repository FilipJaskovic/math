import FJ.SetTheory.PartitionPrinciple.Models.SymmetricNames.WorldFragment
import FJ.SetTheory.PartitionPrinciple.Forcing.Ground.PresetOrdinals

/-! The two-reduction argument uses one specific collapsed array.
Record projections of all old dense tests of the marked order
among the diagram requirements. No assumption on other arrays or
on any choice principle inside the resulting model is needed. -/
namespace CountableGround
open DiagramForcing LocalClasses
open LiftedProbe (Order)
open HorizontalSuffix (Thin)
noncomputable section
variable {D I κ P K : Type 1}

open ProductName SymmetricTree
variable [Order D] [Order P]

open DiagramStage.Construction.Setup Material.Evidence
open Tree Name
namespace Grid
variable {N : Type 1} (Z : Grid D (labels N) κ P K) (U : Schedule P (· ≤ ·))
    (T : Shelf (Node D (labels N) κ)) (A : Dictionary) (B : Roster D N)
    {F : labels N → κ → Bool} {d : Cone D}

open Ground (Above FibreInventory)
variable (L₀ : Schedule D (· ≤ ·))
variable {q t : D} {W J J' : Type 1}

variable (E : Schedule K (grows Z.bit))

variable {Z T A B} {x y : Point D N κ} {j : labels N} {p : D} {k : K}

variable {U E} {L : List Material.Task}

/-- A finite list can be supplied before choosing the language,
the membership relation, or the set on which it is interpreted. -/
def realizes (L : List Material.Task) :=
  ∃ (V : Type 2) (_l : Material.Language V) (_p : Material.Pairing V)
    (_s : Material.Sets V), WellFounded (fun x y : V => x ∈ y) ∧
      Material.Fragment L V ∧ Material.PP V ∧ ¬ Material.FB V

theorem fromRecord {L₀ : Tests D (· ≤ ·)} (L₁ : Tests D (· ≤ ·))
    (u : T.Enough Z.basis Z.mark L)
    (h : Fixed Z U T A B L₀.toSchedule) (a : Function.Injective F)
    (w : Next Z T A B L₁.toSchedule F)
    (b : ∀ Y, U.tested Y → L₁.tested (Z.available F Y)) :
    realizes L := by
  obtain ⟨g,v,i,l⟩ := diagram Z.initialD (L₀.plus L₁)
  obtain ⟨_,j⟩ := L₀.both l
  have k : U.met (Z.cone F g).seen := by
    intro Y t
    obtain ⟨_,o,p,r,m,rfl⟩ := j _ (b Y t)
    exact ⟨p,⟨m,o⟩,r⟩
  have z := archive h a w v i k l
  obtain ⟨m,r⟩ := observe h.basic i k
  obtain ⟨y,p⟩ := Shelf.comparison u.toClosed m r z
  refine ⟨T.World (on F g),_,Shelf.pairing _ _ u.join,y,⟨?_⟩,Shelf.fragment u m r,p⟩
  intro t
  induction t using Shelf.inductionOn with
  | h x k => exact Acc.intro _ k

theorem Program.atArray {L₀ : Tests D (· ≤ ·)} (L₁ : Tests D (· ≤ ·))
    (u : T.Enough Z.basis Z.mark L)
    (h : Fixed Z U T A B L₀.toSchedule) (e : separates Z E)
    {s : Program Z T A B} (m : s.Written E) (a : E.met (CountableGround.compatible Z.bit F))
    (w : s.Run L₁.toSchedule F)
    (b : ∀ Y, U.tested Y → L₁.tested (Z.available F Y)) : realizes L :=
  fromRecord L₁ u h (distinct e a) (next m a w) b

end Grid
end
end CountableGround



namespace DiagramStage.Construction
open LiftedProbe (Order)
open HorizontalProbe (Monoid)
open DiagramStage.System (source endpt root)
open DiagramForcing DiagramSelection LocalClasses
open Ground (Above)
noncomputable section

variable {M N κ : Type 1} [Index M] [Capacity M]


open SymmetricTree Tree
namespace Setup
variable {S : Setup M N} {C : Type 1} [Action (permutations N) C]

open ProductName SymmetricTree.Name
namespace Families

open CountableGround

theorem enoughForList (S : Setup M N) (κ : Type 1) [FitsRows M κ] (L : List Material.Task) :
    (library S κ).Enough (grid S κ).basis (grid S κ).mark L := by
  have k := supportsModel S κ
  refine ⟨k.toClosed,k.grand,?_,k.count⟩
  intro ι s x h f _ v
  exact witnessList (fun i p y =>
    Shelf.request (grid S κ).basis f v ⟨x i,(library S κ).below h i⟩ y p)
end Families
end Setup
end
end DiagramStage.Construction
open DiagramStage.Construction.Setup.Families

#print axioms enoughForList
#print axioms CountableGround.Grid.Program.atArray
