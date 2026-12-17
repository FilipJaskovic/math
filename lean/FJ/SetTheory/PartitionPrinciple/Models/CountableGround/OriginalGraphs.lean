import FJ.SetTheory.PartitionPrinciple.Models.CountableGround.OriginalLabels

/-! The dense conflicts are required only for old names. The
candidate graphs can use different input and output parents.
All tests here are statements about the old marked conditions. -/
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

variable {W : Type 1}

def graphPoint (H : Triples N W) (x : W) (i : labels N) : Point D N κ :=
  Tree.pair none (Tree.pair none (letter A (H.tag x)) (letter A i))
    (Tree.pair none (letter A (H.left x)) (letter A (H.right x)))

def verdict (u : Point D N κ) (H : Triples N W) (x : W) (i : labels N) :=
  Z.basis.mem (graphPoint A H x i) u

def conflictsListed :=
  ∀ u, T.old u → ∃ (W : Type 1) (H : Triples N W),
    U.tested (fails H (verdict Z A u H))

variable {Z U T A}

theorem trial (h : conflictsListed Z U T A) (a : Original Z U T)
    (b : hasLabels T A) (i : initial d) (v : ∃ r, d.seen r)
    (g : U.met (Z.cone F d).seen) : challenged A F d T.old := by
  intro u k
  obtain ⟨W,H,m⟩ := h u k
  refine ⟨P,W,_,H,verdict Z A u H,Z.mark,?_,?_,g _ m⟩
  · intro p q l r
    obtain ⟨s,_,t,z⟩ := (Z.cone F d).common p q l r
    exact ⟨s,t,z⟩
  intro x j
  exact readAt (observe a i g).1
    (pairOld (pairOld (b (H.tag x)) (b j)) (pairOld (b (H.left x)) (b (H.right x)))) k
    (val_pair.trans (pair_match
      (val_pair.trans (pair_match (readLetter A v _) (readLetter A v _)))
      (val_pair.trans (pair_match (readLetter A v _) (readLetter A v _)))))

end Grid
end
end CountableGround

#print axioms CountableGround.Grid.trial
