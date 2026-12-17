import FJ.SetTheory.PartitionPrinciple.Models.SymmetricNames.UncoveredChild
import FJ.SetTheory.PartitionPrinciple.Models.SymmetricNames.NamedFibre

/-! Apply the obstruction directly to a proposed graph between
the two tagged sums. None of the three parent labels are required
to agree. Target tags can change with the child. -/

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

open ProductName SymmetricTree.Name Assemble
namespace SumTest
open Uncovered
variable (u : S.Point κ) (A : Dictionary) {F : labels N → κ → Bool} {d : Cone S.conditions}


def testPoint (S : Setup M N) (κ : Type 1) (A : Dictionary)
    (_ : PUnit.{2}) (x : ULift.{1} Nat → labels N) (i : labels N) : S.Point κ :=
  pair none (pair none (S.indexName κ A (x ⟨0⟩)) (S.indexName κ A i))
    (pair none (S.indexName κ A (x ⟨1⟩)) (S.indexName κ A (x ⟨2⟩)))

omit [Capacity M] in
theorem stable : commutes (testPoint S κ A) := by
  intro g k x i
  unfold testPoint
  rw [move_pair,move_pair,move_pair]
  exact pair_match (pair_match (index_move _ _ _) (index_move _ _ _))
    (pair_match (index_move _ _ _) (index_move _ _ _))

def conflict := (decisions u (testPoint S κ A)).gapTest

theorem dense (h : symmetric M (N:=N) u) (p : Marked S.ground κ) :
    DenseHere p (conflict u A) :=
  (decisions u _).gap_dense (Uncovered.supported u _ h (stable A)) (Size.nat.via ULift.down (by rintro ⟨_⟩ ⟨_⟩ e; exact congrArg ULift.up e)) p

abbrev Pairs (κ : Type 1) := (κ → Prop) × (κ → Prop)

def couple (A : Dictionary) (p : Pairs κ) :=
  pair PUnit.unit (A.pure (L κ) p.1) (A.pure (L κ) p.2)

def proposed (v : Pure) (A : Dictionary) (x y : Pairs κ) :=
  Member (pair PUnit.unit (couple A x) (couple A y)) v

variable (r : (atoms S.ground κ).realized (marked F d) (on F d)) (t : ∃ p, d.seen p)
  (g : met u (testPoint S κ A) F d)
include r t g

theorem query (k : PUnit.{2}) (x : ULift.{1} Nat → labels N) (i : labels N) :
    SymmetricTree.Basis.reads (marked F d) (decisions u (testPoint S κ A) k x i) ↔
      proposed (val (on F d) u) A (reads F (x ⟨0⟩),reads F i)
        (reads F (x ⟨1⟩),reads F (x ⟨2⟩)) := by
  have m : val (on F d) (testPoint S κ A k x i) ≈ₜ
      pair PUnit.unit (couple A (reads F (x ⟨0⟩),reads F i)) (couple A (reads F (x ⟨1⟩),reads F (x ⟨2⟩))) :=
    val_pair.trans (pair_match
      (val_pair.trans (pair_match (index_val A _ t) (index_val A _ t)))
      (val_pair.trans (pair_match (index_val A _ t) (index_val A _ t))))
  rw [actual _ _ r g]
  exact ⟨Member.respects m (Eqv.refl _),Member.respects m.symm (Eqv.refl _)⟩


theorem different (fi : Function.Injective F) (test : check F d (conflict u A))
    {R : (κ → Prop) → (κ → Prop) → Prop}
    (h : OntoRows (Atomic.child F) (image (fun i => i.1 = true) (reads F)) R) :
    ¬ Injects (taggedRows (image (fun i => i.1 = true) (reads F)) R)
      (Visible.both _ (image (fun i => i.1 = true) (reads F))) (proposed (val (on F d) u) A) := by
  intro j
  apply (decisions u (testPoint S κ A)).obstruction
    (d:=marked F d) (fun _ i => i.1 = false) (fun x => ∀ l, (x l).1 = true) test
  constructor
  · intro k x i b e f
    exact injective fi (congrArg Prod.snd
      (j.unique ((query u A r t g k x i).mp e) ((query u A r t g k x b).mp f)))
  intro _ _ i y
  obtain ⟨z,e⟩ := (h.domain (reads F i)).mpr ⟨i,y,rfl⟩
  obtain ⟨n,v,rfl⟩ := (h.range z).mp ⟨_,e⟩
  obtain ⟨⟨l,m⟩,a⟩ := (j.defined (reads F n,reads F i)).mp ⟨⟨n,v,rfl⟩,e⟩
  obtain ⟨⟨l',hl,rfl⟩,⟨m',hm,rfl⟩⟩ := j.within a
  let x : ULift.{1} Nat → labels N
    | ⟨0⟩ => n
    | ⟨1⟩ => l'
    | _ => m'
  refine ⟨PUnit.unit,x,?_,(query u A r t g PUnit.unit x i).mpr a⟩
  rintro ⟨_|_|_⟩
  · exact v
  · exact hl
  exact hm


theorem noInjection (fi : Function.Injective F) (test : check F d (conflict u A))
    (meet : ParentGraph.covered S d) :
    ¬ Injects (taggedRows (AtParent.parentSet F d) (relation F d (ParentGraph.graph S κ)))
      (Visible.both _ (AtParent.parentSet F d)) (proposed (val (on F d) u) A) := by
  obtain ⟨q,k⟩ := t
  have h := ParentGraph.onto q k fi meet
  unfold AtParent.parentSet
  erw [ParentGraph.side_eval false ⟨q,k⟩, ParentGraph.side_eval true ⟨q,k⟩] at h
  erw [ParentGraph.side_eval true ⟨q,k⟩]
  exact different u A r ⟨_,k⟩ g fi test h

end SumTest
end Setup
end
end DiagramStage.Construction

open DiagramStage.Construction.Setup.SumTest
#print axioms dense
#print axioms noInjection
