import FJ.SetTheory.PartitionPrinciple.Models.SymmetricNames.DirectSums

/-! The comparison of the individual summands and the failure
of an injection on their sums, for one and the same parent graph.
The last part tests a supplied ground name, so does not quantify
over new candidates in the ambient model. -/
namespace SymmetricTree.Dictionary
open DiagramForcing Tree

theorem mem (A : Dictionary) {u : Form} {v : Pure} {X : u.Val → Prop}
    (e : v ≈ₜ A.pure (.set u) X) (x : u.Val) :
    Member (A.pure u x) v ↔ X x := by
  constructor
  · intro h
    have k := Member.respects (Eqv.refl _) e h
    change ∃ i : Subtype X, A.pure u x ≈ₜ A.pure u i.val at k
    obtain ⟨⟨y,a⟩,b⟩ := k
    exact (A.faithful _ b : x = y).symm ▸ a
  intro l
  apply Member.respects (Eqv.refl _) e.symm
  exact ⟨⟨x,l⟩,Eqv.refl _⟩

end SymmetricTree.Dictionary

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
namespace Partition
variable (A : Dictionary) {F : labels N → κ → Bool} {d : Cone S.conditions}


def graph (A : Dictionary) (r : Pure) (x y : κ → Prop) :=
  Member (pair PUnit.unit (A.pure (L κ) x) (A.pure (L κ) y)) r

def owns (A : Dictionary) (F : labels N → κ → Bool) (d : Cone S.conditions)
    (r : (κ → Prop) → (κ → Prop) → Prop) :=
  ∃ n : S.Point κ, symmetric M (N:=N) n ∧ r = graph A (val (on F d) n)

omit [Capacity M] in
theorem represents (n : S.Point κ) (h : symmetric M (N:=N) n)
    {r : (κ → Prop) → (κ → Prop) → Prop}
    (v : val (on F d) n ≈ₜ A.pure (Gph (L κ) κ) (fun z => r z.1 z.2)) :
    owns A F d r := by
  refine ⟨n,h,?_⟩
  funext a b
  exact propext (A.mem (u:=Two κ) v (a,b)).symm

def main (F : labels N → κ → Bool) (d : Cone S.conditions) :
    (κ → Prop) → (κ → Prop) → Prop :=
  relation F d (ParentGraph.graph S κ)

def done (F : labels N → κ → Bool) (d : Cone S.conditions) (j : labels N) :=
  ∃ c p, ∃ b : AtParent S j c p, d.seen b.q ∧ ∃ s t w, b.verified s t w F

open AtParent (parentSet)
theorem rows (fi : Function.Injective F) (m : ParentGraph.covered S d)
    (r : ∃ p, d.seen p) (each : ∀ j : labels N, j.1 = true → done F d j) :
    ∀ y, parentSet F d y → ∃ f g, owns A F d f ∧ owns A F d g ∧
      Injects (parentSet F d) (fun z => main F d z y) f ∧
      Injects (fun z => main F d z y) (parentSet F d) g := by
  intro y h
  unfold parentSet at h
  erw [ParentGraph.side_eval true r] at h
  obtain ⟨j,t,rfl⟩ := h
  obtain ⟨c,p,b,u,s,t,w,k⟩ := each j t
  obtain ⟨f,g,_,e,h,_,v,z,_⟩ := b.actual s t w A u m fi k
  exact ⟨f,g,represents A _ (b.one_HS s A) e,represents A _ (b.one_HS t A) h,v,z⟩


def sideOwned (A : Dictionary) (F : labels N → κ → Bool) (d : Cone S.conditions)
    (X : (κ → Prop) → Prop) :=
  ∃ n : S.Point κ, symmetric M (N:=N) n ∧ val (on F d) n ≈ₜ A.pure (ProductName.S κ) X

theorem comparison (u : S.Point κ) (fi : Function.Injective F)
    (m : ParentGraph.covered S d) (r : ∃ p, d.seen p)
    (each : ∀ j : labels N, j.1 = true → done F d j)
    (real : (atoms S.ground κ).realized (marked F d) (on F d))
    (probes : Uncovered.met u (SumTest.testPoint S κ A) F d)
    (test : Uncovered.check F d (SumTest.conflict u A)) :
    let H := parentSet F d
    let B := Atomic.child F
    let R := main F d
    sideOwned A F d B ∧ sideOwned A F d H ∧ owns A F d R ∧ OntoRows B H R ∧
      (∀ y, H y → ∃ f g, owns A F d f ∧ owns A F d g ∧
        Injects H (fun z => R z y) f ∧ Injects (fun z => R z y) H g) ∧
      ¬ Injects (taggedRows H R) (Visible.both _ H) (SumTest.proposed (val (on F d) u) A) := by
  obtain ⟨q,k⟩ := r
  have all : ∀ i, ∃ p : S.conditions, p.contains i := AtParent.all (p:=q)
  have h := ParentGraph.onto q k fi m
  erw [ParentGraph.side_eval false ⟨q,k⟩] at h
  refine ⟨⟨_,ParentGraph.side_HS q all A false,?_⟩,
    ⟨_,ParentGraph.side_HS q all A true,A.evaluate _ _ _⟩,
    represents A _ (ParentGraph.graph_HS q all A) (A.evaluate _ _ _),
    h,rows A fi m ⟨q,k⟩ each,SumTest.noInjection u A real ⟨q,k⟩ probes fi test m⟩
  have e := A.evaluate (on F d) (ProductName.S κ) (ParentGraph.side S κ false)
  rw [ParentGraph.side_eval false ⟨q,k⟩] at e
  exact e

end Partition
end Setup
end
end DiagramStage.Construction
open DiagramStage.Construction.Setup.Partition
#print axioms rows
#print axioms comparison
