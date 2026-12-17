import FJ.SetTheory.PartitionPrinciple.Models.SymmetricNames.ConflictTests

/-! Tables derived from arbitrary putative graph names. The
ground arguments for each atomic test include only the tag and
indices. A test for a graph of an injection uses the child as the
first member of the ordered pair. -/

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
namespace Uncovered
variable {K L : Type 1} (u : S.Point κ) (dest : K → (L → labels N) → labels N → S.Point κ)
  {F : labels N → κ → Bool} {d : Cone S.conditions}

def decisions : S.Decisions κ K L :=
  fun k x i => (atoms S.ground κ).mem (dest k x i) u

def commutes :=
  ∀ (g : permutations N) k x i, move g (dest k x i) ≈ₜ dest k (fun l => g • x l) (g • i)

theorem supported (hu : symmetric M (N:=N) u) (a : commutes dest) :
    (decisions u dest).supported := by
  obtain ⟨U,s,h⟩ := fixed_of hu
  refine ⟨U,s,?_⟩
  intro g z p k x i
  exact ((atoms S.ground κ).mem_move (p:=p) atoms_move (a g k x i) (h g z)).mpr

def probes (P : Marked S.ground κ → Prop) :=
  ∃ k x i, (atoms S.ground κ).memProbes (dest k x i) u P

def met (F : labels N → κ → Bool) (d : Cone S.conditions) :=
  ∀ P, probes u dest P → ∃ c, on F d c ∧ lift S.ground (SymmetricTree.Basis.testAt P) c

theorem actual (r : (atoms S.ground κ).realized (marked F d) (on F d))
    (g : met u dest F d) (k : K) (x : L → labels N) (i : labels N) :
    SymmetricTree.Basis.reads (marked F d) (decisions u dest k x i) ↔
    Member (val (on F d) (dest k x i)) (val (on F d) u) :=
  (atoms S.ground κ).mem_truth r (fun P h => test_read (g P ⟨_,_,_,h⟩))

variable (A : Dictionary) (tag : K → Pure)

def arrow (S : Setup M N) (κ : Type 1) (A : Dictionary) (tag : K → Pure)
    (k : K) (x : PUnit.{2} → labels N) (i : labels N) : S.Point κ :=
  pair none (S.indexName κ A i)
    (pair none (constant (tag k)) (S.indexName κ A (x PUnit.unit)))

def numbered (S : Setup M N) (κ : Type 1) (A : Dictionary) (tag : K → Pure)
    (k : K) (_ : PEmpty.{2} → labels N) (i : labels N) : S.Point κ :=
  pair none (S.indexName κ A i) (constant (tag k))

omit [Capacity M] in
theorem arrow_move : commutes (arrow S κ A tag) := by
  intro g k x i
  unfold arrow
  rw [move_pair,move_pair]
  exact pair_match (index_move _ _ _) (pair_match (move_constant _ _) (index_move _ _ _))

omit [Capacity M] in
theorem numbered_move : commutes (numbered S κ A tag) := by
  intro g k x i
  unfold numbered
  rw [move_pair]
  exact pair_match (index_move _ _ _) (move_constant _ _)

def point (A : Dictionary) (F : labels N → κ → Bool) (i : labels N) :=
  A.pure (ProductName.L κ) (reads F i)

theorem point_inj (fi : Function.Injective F) {i j} (h : point A F i ≈ₜ point A F j) : i = j :=
  ProductName.injective fi (A.faithful _ h)

variable (r : (atoms S.ground κ).realized (marked F d) (on F d)) (t : ∃ p, d.seen p)
include r t

theorem read_arrow (g : met u (arrow S κ A tag) F d)
    (k : K) (x : PUnit.{2} → labels N) (i : labels N) :
    SymmetricTree.Basis.reads (marked F d) (decisions u (arrow S κ A tag) k x i) ↔
    Member (pair PUnit.unit (point A F i) (pair PUnit.unit (tag k) (point A F (x PUnit.unit)))) (val (on F d) u) := by
  have a : val (on F d) (arrow S κ A tag k x i) ≈ₜ
      pair PUnit.unit (point A F i) (pair PUnit.unit (tag k) (point A F (x PUnit.unit))) :=
    val_pair.trans (pair_match (index_val A _ t)
      (val_pair.trans (pair_match (val_constant _) (index_val A _ t))))
  rw [actual _ _ r g]
  exact ⟨Member.respects a (Eqv.refl _),Member.respects a.symm (Eqv.refl _)⟩

theorem read_numbered (g : met u (numbered S κ A tag) F d)
    (k : K) (x : PEmpty.{2} → labels N) (i : labels N) :
    SymmetricTree.Basis.reads (marked F d) (decisions u (numbered S κ A tag) k x i) ↔
    Member (pair PUnit.unit (point A F i) (tag k)) (val (on F d) u) := by
  have a : val (on F d) (numbered S κ A tag k x i) ≈ₜ pair PUnit.unit (point A F i) (tag k) :=
    val_pair.trans (pair_match (index_val A _ t) (val_constant _))
  rw [actual _ _ r g]
  exact ⟨Member.respects a (Eqv.refl _),Member.respects a.symm (Eqv.refl _)⟩

end Uncovered
end Setup
end
end DiagramStage.Construction
open DiagramStage.Construction.Setup.Uncovered
#print axioms supported
#print axioms read_arrow
#print axioms read_numbered
