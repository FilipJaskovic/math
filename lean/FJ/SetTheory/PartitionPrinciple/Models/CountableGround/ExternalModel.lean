import FJ.SetTheory.PartitionPrinciple.Models.CountableGround.ProductArchive

/-! External model construction. No filter, interpreted set,
or truth of a sentence in a symmetric extension is an input.
The countable families, their density and the stated properties
of the records are hypotheses. In particular, this does not
assert the existence of any transitive model of ZFC. -/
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
variable {N : Type 1} (Z : Grid D (labels N) κ P K) (U : Tests P (· ≤ ·))
    (T : Shelf (Node D (labels N) κ)) (A : Dictionary) (B : Roster D N)
    {F : labels N → κ → Bool} {d : Cone D}

open Ground (Above FibreInventory)
variable (L₀ : Tests D (· ≤ ·))
variable {q t : D} {W J J' : Type 1}

variable (E : Tests K (grows Z.bit))

def separates (E : Schedule K (grows Z.bit)) :=
  ∀ i j, i ≠ j → E.tested (fun k => ∃ l a b,
    (Z.bit k).bit i l a ∧ (Z.bit k).bit j l b ∧ a ≠ b)

def after :=
  ∀ F, E.met (CountableGround.compatible Z.bit F) →
    ∃ L₁ : Tests D (· ≤ ·), Next Z T A B L₁.toSchedule F

variable {Z U T A B L₀ E}

theorem distinct {C : Schedule K (grows Z.bit)} (h : separates Z C)
    (a : C.met (CountableGround.compatible Z.bit F)) : Function.Injective F := by
  intro i j w
  apply Classical.byContradiction
  intro u
  obtain ⟨k,v,l,x,y,e,b,n⟩ := a _ (h i j u)
  exact n ((v i l x e).symm.trans ((congrFun w l).trans (v j l y b)))

def wellFoundedExample :=
  ∃ (V : Type 2) (_l : Material.Language V) (_p : Material.Pairing V)
    (_s : Material.Sets V), WellFounded (fun x y : V => x ∈ y) ∧
      Material.ZF V ∧ Material.PP V ∧ ¬ Material.FB V

theorem obtainModel (c : Small D) (u : T.Adequate Z.basis Z.mark)
    (h : Fixed Z U.toSchedule T A B L₀.toSchedule) (e : separates Z E.toSchedule) (w : after Z T A B E) : wellFoundedExample := by
  let L := fun F a => L₀.plus (Classical.choose (w F a))
  obtain ⟨f,a,g,v,i,s,k⟩ := Z.product c U E L
  have n := Classical.choose_spec (w f a)
  have z := archive h (distinct e a) n v i s k
  obtain ⟨m,r⟩ := observe h.basic i s
  obtain ⟨x,y,p⟩ := Shelf.model u m r z
  refine ⟨T.World (on f g),_,Shelf.pairing _ _ u.join,y,⟨?_⟩,x,p⟩
  intro t
  induction t using Shelf.inductionOn with
  | h x k => exact Acc.intro _ k

end Grid
end
end CountableGround

#print axioms CountableGround.Grid.obtainModel
