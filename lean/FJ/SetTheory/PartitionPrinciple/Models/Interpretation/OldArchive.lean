import FJ.SetTheory.PartitionPrinciple.Models.Interpretation.EvidenceBook
import FJ.SetTheory.PartitionPrinciple.Models.Interpretation.EvidencePool
import FJ.SetTheory.PartitionPrinciple.Models.Interpretation.RosterFibre

/-! A record of how a ground family of names is tested.
There is no reference to a material model or to the truth of
PP or FB in these tests. No index for all possible names is
used in building a register or in making a decision table. -/
namespace Material
open SymmetricTree DiagramForcing ProductName LocalClasses
open DiagramStage.Construction.Setup
open LiftedProbe (Order)
open Language Sets
universe u
variable {V : Type u} [Language V]
    {D N κ E : Type 1} [Order D] {B H r a l : V}
namespace Evidence

variable (A : Dictionary) (F : labels N → κ → Bool) (d : Cone D)


open Ground (Above FibreInventory)
open Tree
variable (O : Point D N κ → Prop)

def constantIn (x : Pure) := O (Name.constant x)

def oldOrder (E : Type 1) :=
  ∃ _o : Assemble.WellOrdered E, constantIn O (checkSet A E) ∧ constantIn O (checkOrder A E)

def searched (E : Type 1) :=
  ∀ u, O u → ∃ (C Q : Type 1) (_ : Order C) (Y : Demand N E C Q) (g : Cone C),
    Y.Checked A F (value F d u) g ∧ ∀ q, oldOrder A O (Subtype (Y.site q)) ∧ O (Y.list A q)

def entered :=
  ∀ u, O u → ∃ (K : Dictionary) (E ι G : Type 1) (x : ι → Point D N κ)
      (s : ι → Option (Node D (labels N) κ)) (Y : Book D N κ E ι G x),
    K κ = A κ ∧ u = node ι s x ∧ O (Y.register K) ∧ oldOrder K O E ∧
    (∀ i, ∃ p, d.seen p ∧ Y.reached i p) ∧ searched K F d O E

def compared :=
  ∀ x y, O x → O y → ∃ (W C P P' : Type 1) (q t : D)
    (R : Inventory (labels N) κ W C P P' q t)
    (T : LocalClasses.Language (Above q) (labels N) W) (S : Ledger T C),
    R.Input A F d (fun i => i.1 = false) (value F d x) (value F d y) ∧
    R.Passed F T S ∧ d.seen t ∧ OneFilter.generic T R.has t d ∧
    oldOrder A O (Subtype R.list) ∧ O (R.terms.ordinary A)

def resolved (R : Roster D N) :=
  ∀ j : labels N, j.1 = true →
    ∃ (P : Type 1) (q : D) (Y : FibreInventory (labels N) κ P q), d.seen q ∧
      Y.Passed F ∧ R.Region Y j ∧ O (Y.first A) ∧ O (Y.second A) ∧ O (Y.third A)

def challenged :=
  ∀ u, O u → ∃ (C U : Type 1) (_ : Order C)
    (T : Triples N U) (R : U → labels N → DiagramForcing.Value C)
    (m : C → Node D (labels N) κ), Trial A F d T R m (value F d u)

structure Archive (R : Roster D N) : Prop where
  distinct : Function.Injective F
  seen : ∃ p, d.seen p
  covered : R.held d
  unit : constantIn O ((A PUnit.{2}).code PUnit.unit)
  bool : ∀ t, constantIn O ((A DiagramForcing.Two).code t)
  sorts : ∀ b, O (Roster.side A b)
  graph : O (R.graph A)
  registers : entered A F d O
  pairs : compared A F d O
  rows : resolved A F d O R
  tests : challenged A F d O

structure Realization (V : Type u) [Language V] : Prop where
  sound : ∀ x, O x → Internal V (value F d x)
  full : ∀ z : V, ∃ x, O x ∧ Read (value F d x) z

end Evidence
end Material
