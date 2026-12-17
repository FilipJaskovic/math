import FJ.SetTheory.PartitionPrinciple.Forcing.Names.MarkedBasis
import FJ.SetTheory.PartitionPrinciple.Forcing.Ground.InputTables

/-! Obtain the jointly supported input tables from arbitrary
hereditarily symmetric names. Only the child sort is used for the
two membership tests. -/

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

open SymmetricTree.Name ProductName
abbrev Point (S : Setup M N) (κ : Type 1) := Name (S.Forcing κ)
namespace Atomic
variable (A : Dictionary) (X E : S.Point κ) {F : labels N → κ → Bool} {d : Cone S.conditions}


def restrict {P : Type 1} [Order P] (A : Prop) (v : Value P) : Value P where
  holds p := A ∧ v.holds p
  stronger h u := ⟨u.1,v.stronger h u.2⟩
  regular := by
    intro p h
    obtain ⟨_,_,k,_⟩ := h p Order.rfl
    refine ⟨k,v.regular ?_⟩
    intro q k
    obtain ⟨r,l,_,e⟩ := h q k
    exact ⟨r,l,e⟩

def couple (S : Setup M N) (κ : Type 1) (A : Dictionary) (i j : labels N) : S.Point κ :=
  pair none (S.indexName κ A i) (S.indexName κ A j)

def tables : Ground.Membership S.ground κ where
  X i := restrict (i.1 = false) ((atoms S.ground κ).mem (S.indexName κ A i) X)
  E i j := restrict (i.1 = false ∧ j.1 = false) ((atoms S.ground κ).mem (couple S κ A i j) E)

theorem child_sort : childrenOnly (tables A X E) := fun _ _ h => h.1

omit [Capacity M] in
theorem couple_move (g : permutations N) (i j : labels N) :
    move g (couple S κ A i j) ≈ₜ couple S κ A (g • i) (g • j) := by
  unfold couple
  rw [move_pair]
  exact pair_match (index_move _ _ _) (index_move _ _ _)

theorem sort_move (g : permutations N) (i : labels N) :
    (g • i).1 = i.1 := Colored.stable (kind:=sort N) g i

theorem agrees (g : permutations N) (a : move g X ≈ₜ X) (b : move g E ≈ₜ E) :
    (tables A X E).agrees g := by
  constructor
  · intro i p
    exact and_congr (by rw [sort_move g i])
      ((atoms S.ground κ).mem_move atoms_move (index_move A i g) a)
  intro i j p
  exact and_congr (by rw [sort_move g i,sort_move g j])
    ((atoms S.ground κ).mem_move atoms_move (couple_move A g i j) b)

theorem has_support (h : symmetric M (N:=N) X) (k : symmetric M (N:=N) E) :
    hasSupport (tables A X E) := by
  obtain ⟨U,r,u⟩ := fixed_of h
  obtain ⟨V,s,v⟩ := fixed_of k
  exact ⟨_,r.either s,fun g l => agrees A X E g
    (u g (fun _ e => l _ (.inl e))) (v g (fun _ e => l _ (.inr e)))⟩

def tests (P : Marked S.ground κ → Prop) :=
  (∃ i, (atoms S.ground κ).memProbes (S.indexName κ A i) X P) ∨
    ∃ i j, (atoms S.ground κ).memProbes (couple S κ A i j) E P

def met (F : labels N → κ → Bool) (d : Cone S.conditions) :=
  ∀ P, tests A X E P → ∃ c, on F d c ∧ lift S.ground (SymmetricTree.Basis.testAt P) c

omit [Capacity M] in
theorem couple_val (i j : labels N) (seen : ∃ p, d.seen p) :
    val (on F d) (couple S κ A i j) ≈ₜ
      pair PUnit.unit (A.pure (L κ) (reads F i)) (A.pure (L κ) (reads F j)) :=
  val_pair.trans (pair_match (index_val A i seen) (index_val A j seen))

end Atomic
end Setup
end
end DiagramStage.Construction
open DiagramStage.Construction.Setup.Atomic
#print axioms has_support
#print axioms child_sort
