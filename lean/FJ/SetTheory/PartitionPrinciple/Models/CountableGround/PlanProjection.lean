import FJ.SetTheory.PartitionPrinciple.Models.CountableGround.PlanComparison

/-! Project the starting strengthened binary conditions into the
first order. Their possible diagram endpoints form a dense set after
the array is fixed. The queries for each endpoint are separately
included in the original binary schedule. -/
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

abbrev Jobs (Z : Grid D I κ P K) := ∀ p k, Probe Z p k

namespace Jobs
variable (s : Jobs Z)

def atStart (p : D) (b : K) := ∃ k, (s p k).key = b
def atEnd (F : labels N → κ → Bool) (t : D) :=
  ∃ p k, (Z.bit (s p k).key).Read F ∧ (s p k).finish = t

structure Initial : Prop where
  all : ∀ p, E.tested (s.atStart p)
  questions : ∀ p k X, (s p k).tests X → E.tested X

theorem original : s.Initial (Schedule.all K (grows Z.bit)) :=
  ⟨fun p k => ⟨_,(s p k).extendsK,k,rfl⟩,fun p k => (s p k).dense⟩

variable {s E}

theorem next (a : s.Initial E) (u : E.met (CountableGround.compatible Z.bit F)) :
    reaches (· ≤ ·) (s.atEnd F) := by
  intro p
  obtain ⟨_,r,k,rfl⟩ := u _ (a.all p)
  exact ⟨_,(s p k).extendsD,p,k,r,rfl⟩

theorem questions (a : s.Initial E) (u : E.met (CountableGround.compatible Z.bit F))
    (p : D) (k : K) : (s p k).meets F :=
  fun X r => u _ (a.questions p k X r)

end Jobs


abbrev PairJobs (Z : Grid D (labels N) κ P K) (T : Shelf (Node D (labels N) κ))
    (A : Dictionary) (x y : Point D N κ) := ∀ p k, PairStep Z T A x y p k

abbrev ParentJobs (Z : Grid D (labels N) κ P K) (T : Shelf (Node D (labels N) κ))
    (A : Dictionary) (B : Roster D N) (j : labels N) :=
  ∀ p k, ParentStep Z T A B j p k

def PairJobs.base (s : PairJobs Z T A x y) : Jobs Z :=
  fun p k => (s p k).toProbe

def ParentJobs.base (s : ParentJobs Z T A B j) : Jobs Z :=
  fun p k => (s p k).toProbe

structure Program (Z : Grid D (labels N) κ P K) (T : Shelf (Node D (labels N) κ))
    (A : Dictionary) (B : Roster D N) where
  pairs : ∀ x y, T.old x → T.old y → PairJobs Z T A x y
  fibres : ∀ j : labels N, j.1 = true → ParentJobs Z T A B j

namespace Program
variable (s : Program Z T A B)

structure Written : Prop where
  localTest : ∀ x y h m, (s.pairs x y h m).base.Initial E
  parentTest : ∀ j h, (s.fibres j h).base.Initial E

theorem written : s.Written (Schedule.all K (grows Z.bit)) :=
  ⟨fun _ _ _ _ => Jobs.original _,fun _ _ => Jobs.original _⟩

structure Run (F : labels N → κ → Bool) : Prop where
  localEnd : ∀ x y h m, L₀.tested ((s.pairs x y h m).base.atEnd F)
  localResult : ∀ x y h m p k, (s.pairs x y h m p k).answers L₀ F
  parentEnd : ∀ j h, L₀.tested ((s.fibres j h).base.atEnd F)
  parentResult : ∀ j h p k, (s.fibres j h p k).answers F

end Program
end Grid
end
end CountableGround

#print axioms CountableGround.Grid.Jobs.next
