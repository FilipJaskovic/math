import FJ.SetTheory.PartitionPrinciple.Models.CountableGround.OriginalTests

/-! Reading checks on names for points, ordered pairs and graph
entries on the fixed basis. The stock only needs the original
labels and individual check names for the indicated tag alphabets. -/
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


def letter (i : labels N) : Point D N κ := A.name (L κ) (label i)

def hasLabels := ∀ i, T.old (letter A i)

variable {Z T A U}

omit [Order D] in
theorem pairOld {x y : Point D N κ} (h : T.old x) (j : T.old y) :
    T.old (Tree.pair none x y) :=
  T.fork (T.fork h h) (T.fork h j)

theorem readLetter (A : Dictionary) (v : ∃ p, d.seen p) (i : labels N) :
    value F d (letter A i) ≈ₜ A.pure (L κ) (reads F i) := by
  have h := A.evaluate (on F d) (L κ) (label i)
  rwa [label_eval v] at h

theorem readAt (a : T.Observed Z.basis Z.mark (Z.cone F d) (on F d))
    {x y : Point D N κ} {z : Pure}
    (h : T.old x) (k : T.old y) (m : value F d x ≈ₜ z) :
    (∃ p, on F d (Z.mark p) ∧ (Z.basis.mem x y).holds p) ↔
      Member z (value F d y) :=
  (a.mem h k).trans ⟨Member.respects m (Eqv.refl _),Member.respects m.symm (Eqv.refl _)⟩


theorem readRestricted (a : T.Observed Z.basis Z.mark (Z.cone F d) (on F d))
    {x y : Point D N κ} {z : Pure} {c : Prop} {r : P → Prop}
    (b : ∀ p, r p ↔ c ∧ (Z.basis.mem x y).holds p)
    (h : T.old x) (k : T.old y) (m : value F d x ≈ₜ z) :
    (∃ p, on F d (Z.mark p) ∧ r p) ↔ c ∧ Member z (value F d y) := by
  rw [← readAt a h k m]
  constructor
  · rintro ⟨p,l,t⟩
    have g := (b p).mp t
    exact ⟨g.1,p,l,g.2⟩
  rintro ⟨o,p,l,t⟩
  exact ⟨p,l,(b p).mpr ⟨o,t⟩⟩

omit [Order D] in
theorem namesOf {A' : Dictionary} (e : A' κ = A κ) (h : hasLabels T A) :
    hasLabels T A' := by
  intro i
  have p : letter (D:=D) (κ:=κ) A' i = letter A i := by
    unfold letter L
    simp only [Dictionary.name,e]
  rw [p]
  exact h i

end Grid
end
end CountableGround

#print axioms CountableGround.Grid.readRestricted
