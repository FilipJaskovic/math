import FJ.SetTheory.PartitionPrinciple.Models.CountableGround.OriginalBooks

/-! Input clauses determined before either filter is used. The
second round of tests for a pair of names can be specified on
the original diagram order after the binary array has been fixed. -/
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


structure Describes (x y : Point D N κ) (Y : Inventory (labels N) κ W P J J' q t) : Prop where
  uses : Y.mark = Z.mark
  domain : ∀ i p, Y.entry Y.X i p ↔ i.1 = false ∧
    (Z.basis.mem (letter A i) x).holds p
  relates : ∀ i j p, Y.entry (Y.row i) j p ↔ (i.1 = false ∧ j.1 = false) ∧
    (Z.basis.mem (Tree.pair none (letter A i) (letter A j)) y).holds p
  wide : ∀ r i, ∃ u, r ≤ u ∧ Y.has u i
  alphabet : oldOrder A T.old (Subtype Y.list)
  terms : T.old (Y.terms.ordinary A)

def listed (F : labels N → κ → Bool) (x y : Point D N κ) (t : D) :=
  ∃ (W J J' : Type 1) (q : D) (Y : Inventory (labels N) κ W P J J' q t)
      (H : LocalClasses.Language (Above q) (labels N) W) (S : Ledger H P),
    Describes Z T A x y Y ∧ Y.Passed F H S ∧
    (∀ r E, OneFilter.tests H Y.has t r E → records L₀ E)

def pairsReady (F : labels N → κ → Bool) :=
  ∀ x y, T.old x → T.old y → ∃ E, L₀.tested E ∧ ∀ t, E t → listed Z T A L₀ F x y t

variable {Z U T A B L₀}

theorem inputs {x y : Point D N κ} {Y : Inventory (labels N) κ W P J J' q t}
    (h : Describes Z T A x y Y) (a : T.Observed Z.basis Z.mark (Z.cone F d) (on F d))
    (b : hasLabels T A) (v : ∃ r, d.seen r) (k : T.old x) (l : T.old y) :
    Y.Input A F d (fun i => i.1 = false) (value F d x) (value F d y) := by
  constructor
  · intro i
    unfold Inventory.hit
    rw [h.uses]
    exact readRestricted a (h.domain i) (b i) k (readLetter A v i)
  intro i j
  unfold Inventory.hit
  rw [h.uses]
  exact readRestricted a (h.relates i j) (pairOld (b i) (b j)) l
    (val_pair.trans (pair_match (readLetter A v i) (readLetter A v j)))


theorem compare (h : pairsReady Z T A L₀ F)
    (a : T.Observed Z.basis Z.mark (Z.cone F d) (on F d)) (b : hasLabels T A)
    (v : ∃ r, d.seen r) (w : L₀.met d.seen) :
    compared A F d T.old := by
  intro x y k l
  obtain ⟨E,m,r⟩ := h x y k l
  obtain ⟨u,j,o⟩ := w _ m
  obtain ⟨W,J,J',q,Y,H,S,z,f,e⟩ := r u o
  refine ⟨W,P,J,J',q,u,Y,H,S,inputs z a b v k l,f,j,?_,z.alphabet,z.terms⟩
  intro p c X n
  have t : Basis.tests d X := w _ (e p X n)
  exact t.hit c (OneFilter.dense H Y.has _ z.wide n)

end Grid
end
end CountableGround

#print axioms CountableGround.Grid.compare
