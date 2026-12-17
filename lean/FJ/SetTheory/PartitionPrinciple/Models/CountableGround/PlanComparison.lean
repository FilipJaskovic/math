import FJ.SetTheory.PartitionPrinciple.Models.CountableGround.ExternalModel

/-! A family of instructions indexed by a diagram and a binary
condition. Its answers can involve new subsets of the original
ground sets. The data used to ask the questions are fixed. -/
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

structure Probe (Z : Grid D I κ P K) (p : D) (k : K) where
  key : K
  finish : D
  tests : (K → Prop) → Prop
  extendsK : grows Z.bit k key
  extendsD : p ≤ finish
  dense : ∀ X, tests X → reaches (grows Z.bit) X

structure PairStep (x y : Point D N κ) (p : D) (k : K) extends Probe Z p k where
  codes : Type 1
  first : Type 1
  second : Type 1
  base : D
  data : Inventory (labels N) κ codes P first second base finish
  old : Describes Z T A x y data

structure ParentStep (j : labels N) (p : D) (k : K) extends Probe Z p k where
  codes : Type 1
  data : FibreInventory (labels N) κ codes finish
  area : B.Region data j
  forward : T.old (data.first A)
  backward : T.old (data.second A)
  square : T.old (data.third A)

variable {Z T A B} {x y : Point D N κ} {j : labels N} {p : D} {k : K}

def Probe.meets (s : Probe Z p k) (F : labels N → κ → Bool) :=
  ∀ X, s.tests X → ∃ l, (Z.bit l).Read F ∧ X l

def PairStep.passed (s : PairStep Z T A x y p k) (F : labels N → κ → Bool) :=
  ∃ (H : LocalClasses.Language (Above s.base) (labels N) s.codes) (C : Ledger H P),
    s.data.Passed F H C

def PairStep.tested (s : PairStep Z T A x y p k) (F : labels N → κ → Bool) :=
  ∃ (H : LocalClasses.Language (Above s.base) (labels N) s.codes) (C : Ledger H P),
    s.data.Passed F H C ∧ ∀ r X, OneFilter.tests H s.data.has s.finish r X → records L₀ X

def PairStep.answers (s : PairStep Z T A x y p k) (F : labels N → κ → Bool) :=
  (Z.bit s.key).Read F → s.meets F → s.tested L₀ F

def ParentStep.answers (s : ParentStep Z T A B j p k) (F : labels N → κ → Bool) :=
  (Z.bit s.key).Read F → s.meets F → s.data.Passed F

end Grid
end
end CountableGround
