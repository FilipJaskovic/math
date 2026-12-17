import FJ.SetTheory.PartitionPrinciple.Logic.Paper.MemberChoice
import FJ.SetTheory.PartitionPrinciple.Logic.Paper.Sections
import FJ.SetTheory.PartitionPrinciple.Logic.Paper.Chains
import FJ.SetTheory.PartitionPrinciple.Logic.Paper.LongPowers
import FJ.SetTheory.PartitionPrinciple.Logic.Paper.Spectrum
import FJ.SetTheory.PartitionPrinciple.Models.Consequences.Conclusions

/-! The statements have no extra constants, function symbols or predicates.
The main sentence shares witnesses for ω, ω₁, W, B and H. The sharper
version also specifies W = ω₂. -/

namespace ChoiceProofs.Logic.Paper
open SymmetricTree.Shelf (push)
open Material (Language Pairing Sets)
open Material.Language Material.Sets
open Formula
variable {V : Type 2} [Language V] {n : Nat} {v : Fin n → V}

open Material.Cardinals
variable [Sets V] [Pairing V]

def assertions (o K W B H : Fin n) : Formula n :=
  .and (naturals o)
    (.and (nextCardinal o K)
    (.and (powerset B K)
    (.and (counterexample o B H)
    (.and (projection B H)
    (.and (width B W)
    (.and (width H W)
    (.and (classification B H)
    (.and (chains H)
    (.and (allAssignments B H W)
    (.and (exponent o B B) (powerScale K B H)))))))))))

def conclusions (o K W B H : Fin n) : Formula n :=
  .and (nextCardinal K W) (assertions o K W B H)

def mainStatement : Sentence := .ex (.ex (.ex (.ex (.ex (assertions v4 v3 v2 v1 v0)))))

def joint : Sentence := .ex (.ex (.ex (.ex (.ex (conclusions v4 v3 v2 v1 v0)))))

variable [Base V]

theorem sat_assertions {o K W B H : Fin n}
    (a : MainConclusions (v o) (v K) (v W) (v H)) (b : v B = power (v K)) :
    Sat (assertions o K W B H) v := by
  have p : Classification (v B) (v H) (v W) := b.symm ▸ a.witness.classification
  have r := a.first
  have f : NextOrdinal (v o) (v K) :=
    ⟨r.transitive,r.ordinals,r.short,r.long,r.order,r.bound⟩
  simp only [assertions,sat_and,sat_nextCardinal,sat_powerset,sat_width,sat_counterexample,
    sat_exponent,sat_powerScale]
  refine ⟨sat_naturals r.naturals,f,b,?_,?_,p.children,p.parents,
    comparison p,sat_chains p,sat_assignments p,?_,?_⟩
  · rw [b]
    exact ⟨a.witness.subset,a.witness.countable,a.witness.partition,a.witness.gap⟩
  · apply sat_projection
    rw [b]
    exact a.projection
  · rw [b]
    exact a.streams
  rw [b]
  exact a.powers.scale

theorem sat_mainStatement {o K W H : V} (a : MainConclusions o K W H)
    (w : Fin 0 → V) : Sat mainStatement w :=
  (sat_ex _).mpr ⟨o,(sat_ex _).mpr ⟨K,(sat_ex _).mpr ⟨W,(sat_ex _).mpr ⟨power K,
    (sat_ex _).mpr ⟨H,sat_assertions a rfl⟩⟩⟩⟩⟩

theorem sat_conclusions {o K W B H : Fin n}
    (a : TheoremsAB (v o) (v K) (v W) (v H)) (b : v B = power (v K)) :
    Sat (conclusions o K W B H) v :=
  (sat_and _ _).mpr ⟨(sat_nextCardinal _ _).mpr a.second,
    sat_assertions a.toMainConclusions b⟩

theorem sat_joint {o K W H : V} (a : TheoremsAB o K W H) (w : Fin 0 → V) : Sat joint w :=
  (sat_ex _).mpr ⟨o,(sat_ex _).mpr ⟨K,(sat_ex _).mpr ⟨W,(sat_ex _).mpr ⟨power K,
    (sat_ex _).mpr ⟨H,sat_conclusions a rfl⟩⟩⟩⟩⟩

end ChoiceProofs.Logic.Paper
