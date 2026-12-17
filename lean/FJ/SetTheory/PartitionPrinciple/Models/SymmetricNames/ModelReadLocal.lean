import FJ.SetTheory.PartitionPrinciple.Models.Interpretation.ModelUseTuple
import FJ.SetTheory.PartitionPrinciple.Models.SymmetricNames.NamedInput
import FJ.SetTheory.PartitionPrinciple.Forcing.Queries.CompleteQueries

/-! From the ordinary name for the tuple all the way to a single
set of ordered pairs witnessing quotient reversal inside V. Support and density are ground facts. The conditional
comparison of the evaluated tuple has no binary genericity premise. The name and both sets of clauses are fixed in advance. -/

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

open Ground
variable {X E : S.Point κ} {D T : V}

omit [Capacity M] in
theorem codes {U : Type 1} {a l t : V} {u : Pure}
    (h : Displays A (L κ) (Atomic.child F) (el B))
    (Xv : Read (val (on F d) X) D) (Ev : Read (val (on F d) E) T)
    (sub : Material.sub D B) (part : Material.Partition D T)
    (ord : Material.Indexing A U a l) (tags : Material.Tags A V)
    (result : Atomic.certificate A X E U F d u) (tr : Read u t) :
    ∃ j, Material.Codes D T j := by
  obtain ⟨v,e,k,l₁,l₂⟩ := result
  have r : Material.Internal V (A.pure (block κ U) v.tuple) := ⟨t,tr.change e⟩
  apply r.tuple.codes part ord tags _ _ k
  · rw [l₁]
    exact h.restrict sub Xv
  rw [l₂]
  exact h.relation sub part Ev

variable [Cuts κ] {c : Bits (labels N) κ} {d₀ : S.conditions}
    (e : PreparedInput (Setup.Atomic.tables A X E) c d₀)
    (k : Rules e.both.main) (l : Rules e.both.next)

def localName := Atomic.output A X E e (k.mainClauses e.both.firstRows e.both.same)
  (l.goIn e.both.singleFibre (a:=e.both.inMiddle) rfl)

theorem localName_HS : symmetric M (N:=N) (localName e k l) :=
  Atomic.output_HS A X E e _ _

def tests (P : Bits (labels N) κ → Prop) :=
  Alongside.binary (R:=e.both.firstRows) (R':=e.both.singleFibre) k l P

theorem dense {P} (h : tests e k l P) (t : Bits (labels N) κ) : t.Dense P :=
  Alongside.dense k l h t

end Interpretation
end Setup
end
end DiagramStage.Construction
open DiagramStage.Construction.Setup.Interpretation

#print axioms codes



namespace DiagramStage.Construction.Ordinals
open DiagramForcing Ground Setup Setup.Atomic SymmetricTree
open Setup.Interpretation
theorem ground (A : Dictionary) (X E : S.Point RowLength)
    (h : symmetric CodeSize (N:=Labels) X) (k : symmetric CodeSize (N:=Labels) E)
    (c : Bits (labels Labels) RowLength) (d : S.conditions) :
    ∃ (e : PreparedInput (Setup.Atomic.tables A X E) c d)
      (u : Rules e.both.main) (v : Rules e.both.next),
      d ≤ e.both.t ∧ c.Extends e.both.b.bits ∧
      symmetric CodeSize (N:=Labels) (localName e u v) ∧
      ∀ P, tests e u v P → ∀ x, Bits.Dense x P := by
  obtain ⟨e,a,b,⟨u⟩,⟨v⟩,_⟩ := prepareNames A X E h k c d
  exact ⟨e,u,v,a,b,localName_HS e u v,fun _ m x => dense e u v m x⟩
end DiagramStage.Construction.Ordinals
#print axioms DiagramStage.Construction.Ordinals.ground
