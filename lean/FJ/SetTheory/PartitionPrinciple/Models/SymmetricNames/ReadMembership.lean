import FJ.SetTheory.PartitionPrinciple.Models.SymmetricNames.AtomicMembership

/-! Interpretation of the original subset and relation using only
the set of dense tests associated to their two names. -/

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
namespace Atomic
variable (A : Dictionary) (X E : S.Point κ) {F : labels N → κ → Bool} {d : Cone S.conditions}


variable (cover : (atoms S.ground κ).realized (marked F d) (on F d))
  (seen : ∃ p, d.seen p) (generic : met A X E F d)



omit [Capacity M] in
theorem restrict_read {P : Type 1} [Order P] (f : Cone P) (l : Prop) (v : Value P) :
    SymmetricTree.Basis.reads f (restrict l v) ↔ l ∧ SymmetricTree.Basis.reads f v := by
  constructor
  · rintro ⟨p,k,h,a⟩
    exact ⟨h,p,k,a⟩
  rintro ⟨h,p,k,a⟩
  exact ⟨p,k,h,a⟩

include cover seen generic

theorem set_mem (i : labels N) :
    SymmetricTree.Basis.reads (marked F d) ((tables A X E).X i) ↔
      i.1 = false ∧ Member (A.pure (L κ) (reads F i)) (val (on F d) X) := by
  refine (restrict_read _ _ _).trans (and_congr Iff.rfl ?_)
  have u : (atoms S.ground κ).MemTest (marked F d) (S.indexName κ A i) X :=
    fun P h => test_read (generic P (.inl ⟨_,h⟩))
  refine ((atoms S.ground κ).mem_truth cover u).trans ?_
  have k := index_val (F:=F) A i seen
  exact ⟨Member.respects k (Eqv.refl _),Member.respects k.symm (Eqv.refl _)⟩

theorem rel_mem (i j : labels N) :
    SymmetricTree.Basis.reads (marked F d) ((tables A X E).E i j) ↔
      (i.1 = false ∧ j.1 = false) ∧
        Member (pair PUnit.unit (A.pure (L κ) (reads F i)) (A.pure (L κ) (reads F j))) (val (on F d) E) := by
  refine (restrict_read _ _ _).trans (and_congr Iff.rfl ?_)
  have u : (atoms S.ground κ).MemTest (marked F d) (couple S κ A i j) E :=
    fun P h => test_read (generic P (.inr ⟨_,_,h⟩))
  refine ((atoms S.ground κ).mem_truth cover u).trans ?_
  have k := couple_val (F:=F) A i j seen
  exact ⟨Member.respects k (Eqv.refl _),Member.respects k.symm (Eqv.refl _)⟩

omit cover seen generic in
def child (F : labels N → κ → Bool) (u : κ → Prop) :=
  ∃ i, i.1 = false ∧ reads F i = u

omit cover seen generic in
def subset (F : labels N → κ → Bool) (d : Cone S.conditions) (u : κ → Prop) :=
  child F u ∧ Member (A.pure (L κ) u) (val (on F d) X)

omit cover seen generic in
def rows (F : labels N → κ → Bool) (d : Cone S.conditions) (u v : κ → Prop) :=
  (child F u ∧ child F v) ∧
    Member (pair PUnit.unit (A.pure (L κ) u) (A.pure (L κ) v)) (val (on F d) E)

omit cover seen generic in
theorem reading (w : Table S.ground κ) (u : κ → Prop) :
    ProductName.value F d w u ↔ ∃ i, reads F i = u ∧
      SymmetricTree.Basis.reads (marked F d) (w i) := by
  constructor
  · rintro ⟨p,i,h,k,l,t⟩
    exact ⟨i,t,p,⟨k,h⟩,l⟩
  rintro ⟨i,u,p,⟨k,h⟩,l⟩
  exact ⟨p,i,h,k,l,u⟩

theorem domain :
    ProductName.value F d (tables A X E).X = subset A X F d := by
  funext u
  apply propext
  rw [reading]
  constructor
  · rintro ⟨i,rfl,h⟩
    obtain ⟨k,v⟩ := (set_mem A X E cover seen generic i).mp h
    exact ⟨⟨i,k,rfl⟩,v⟩
  rintro ⟨⟨i,k,rfl⟩,m⟩
  exact ⟨i,rfl,(set_mem A X E cover seen generic i).mpr ⟨k,m⟩⟩

theorem relation :
    (fun u v => ∃ i, reads F i = u ∧ ProductName.value F d ((tables A X E).E i) v) =
    rows A E F d := by
  funext u v
  apply propext
  constructor
  · rintro ⟨i,rfl,h⟩
    obtain ⟨j,rfl,t⟩ := (reading _ _).mp h
    obtain ⟨⟨e,f⟩,k⟩ := (rel_mem A X E cover seen generic i j).mp t
    exact ⟨⟨⟨_,e,rfl⟩,⟨_,f,rfl⟩⟩,k⟩
  rintro ⟨⟨⟨i,e,rfl⟩,⟨j,f,rfl⟩⟩,h⟩
  exact ⟨i,rfl,(reading _ _).mpr ⟨j,rfl,
    (rel_mem A X E cover seen generic i j).mpr ⟨⟨e,f⟩,h⟩⟩⟩

end Atomic
end Setup
end
end DiagramStage.Construction

open DiagramStage.Construction.Setup.Atomic
#print axioms domain
#print axioms relation
