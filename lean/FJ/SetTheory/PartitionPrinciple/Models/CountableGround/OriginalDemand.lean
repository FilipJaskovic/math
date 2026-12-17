import FJ.SetTheory.PartitionPrinciple.Models.CountableGround.OriginalGraphs

/-! Original dense sets for selecting witnesses from a family
indexed by an old alphabet. The list of candidates names its own
alphabet in exactly the same stock. -/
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

variable (E : Type 1)

def requested :=
  ∀ u, T.old u → ∃ (Q : Type 1) (Y : Demand N E P Q),
    U.tested Y.prepare ∧ (∀ q k, records U (Y.hit q k)) ∧
    (∀ k i p, (Y.rule k i).holds p ↔ i.1 = false ∧
      (Z.basis.mem (Tree.pair none (letter A i) (constant ((A E).code k))) u).holds p) ∧
    (∀ q, oldOrder A T.old (Subtype (Y.site q)) ∧ T.old (Y.list A q))

variable {Z U T A E}

omit [Order D] in
theorem oldTag (h : oldOrder A T.old E) (j : E) : T.old (constant ((A E).code j)) := by
  obtain ⟨_,k,_⟩ := h
  unfold constantIn Material.checkSet at k
  simp only [Dictionary.pure,constant,Tree.map] at k
  exact T.below k ⟨j,trivial⟩

theorem search (h : requested Z U T A E) (a : Original Z U T)
    (b : hasLabels T A) (l : oldOrder A T.old E) (i : initial d)
    (v : ∃ r, d.seen r) (g : U.met (Z.cone F d).seen) :
    searched A F d T.old E := by
  intro u k
  obtain ⟨Q,Y,t,o,r,w⟩ := h u k
  refine ⟨P,Q,_,Y,Z.cone F d,⟨?_,g _ t,fun q j => g _ (o q j)⟩,w⟩
  intro j n
  exact readRestricted (observe a i g).1 (r j n) (pairOld (b n) (oldTag l j)) k
    (val_pair.trans (pair_match (readLetter A v n) (val_constant _)))

end Grid
end
end CountableGround

#print axioms CountableGround.Grid.search
