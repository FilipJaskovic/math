import FJ.SetTheory.PartitionPrinciple.Models.Interpretation.ModelReadParent
import FJ.SetTheory.PartitionPrinciple.Forcing.Queries.ParentQueries
import FJ.SetTheory.PartitionPrinciple.Models.SymmetricNames.TaggedWitness

/-! Use the forcing checks on the exact parent, fibre and proposed
sum graph names. Only the individual name values involved in each
comparison have to be interpreted in the smaller structure. -/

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
open Material (Read Displays Entries el edge)
namespace Interpretation
universe u
variable {V : Type u} [Material.Language V] [Material.Sets V] [Material.Pairing V]
  {A : Dictionary} {F : labels N → κ → Bool} {d : Cone S.conditions}
  {B H r : V}

structure Parent (A : Dictionary) (F : labels N → κ → Bool)
    (d : Cone S.conditions) (B H r : V) : Prop where
  children : Displays A (L κ) (Atomic.child F) (el B)
  parents : Displays A (L κ) (AtParent.parentSet F d) (el H)
  entries : Entries A (L κ) (L κ) (Partition.main F d) r
  fn : Material.Maps (el B) (el H) r
  onto : Material.Onto (el H) r

omit [Capacity M] in
theorem parent (q : S.conditions) (h : d.seen q) (fi : Function.Injective F)
    (meet : ParentGraph.covered S d)
    (b : Read (val (on F d) (A.name (ProductName.S κ) (ParentGraph.side S κ false))) B)
    (p : Read (val (on F d) (A.name (ProductName.S κ) (ParentGraph.side S κ true))) H)
    (u : Read (val (on F d) (A.name (Gph (L κ) κ) (ParentGraph.graph S κ))) r) :
    Parent A F d B H r := by
  have t := ParentGraph.onto q h fi meet
  have cb := (b.change (A.evaluate _ _ _)).set
  have cp := (p.change (A.evaluate _ _ _)).set
  have e : Entries A (L κ) (L κ) (Partition.main F d) r :=
    Read.graph (u.change (A.evaluate _ _ _))
  have a := e.parent cb cp t
  erw [ParentGraph.side_eval false ⟨q,h⟩] at cb
  exact ⟨cb,cp,e,a.1,a.2⟩

variable (P : Parent A F d B H r)
include P

theorem oneParent {j : labels N} {c : Bits (labels N) κ} {p : S.conditions}
    (b : AtParent S j c p) (s t : b.fromOne) (w : b.fromPair)
    (seen : d.seen b.q) (meet : ParentGraph.covered S d)
    (fi : Function.Injective F) (e : b.verified s t w F)
    {i f g : V} (l : Read (A.pure (L κ) (reads F j)) i)
    (x : Read (val (on F d) (b.single A s)) f)
    (y : Read (val (on F d) (b.single A t)) g) :
    Material.Injection (el H) (fun z => edge r z i) f ∧
    Material.Injection (fun z => edge r z i) (el H) g := by
  obtain ⟨_,_,_,v,u,_,k,m,_⟩ := b.actual s t w A seen meet fi e
  have o := P.entries.over l
  exact ⟨(x.change v).graph.injection P.parents o k,
    (y.change u).graph.injection o P.parents m⟩

theorem obstruction (u : S.Point κ) (fi : Function.Injective F)
    (m : ParentGraph.covered S d) (seen : ∃ p, d.seen p)
    (real : (atoms S.ground κ).realized (marked F d) (on F d))
    (probes : Uncovered.met u (SumTest.testPoint S κ A) F d)
    (test : Uncovered.check F d (SumTest.conflict u A))
    {j : V} (h : Read (val (on F d) u) j) :
    ¬ Material.Injection (Material.tagged H r) (el (Material.Sets.prod H H)) j :=
  P.entries.deny P.parents h (SumTest.noInjection u A real seen probes fi test m)

end Interpretation
end Setup
end
end DiagramStage.Construction
open DiagramStage.Construction.Setup.Interpretation

#print axioms parent
#print axioms oneParent
#print axioms obstruction
