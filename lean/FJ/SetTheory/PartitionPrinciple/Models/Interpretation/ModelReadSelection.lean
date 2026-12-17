import FJ.SetTheory.PartitionPrinciple.Models.Interpretation.ModelReadTuple
import FJ.SetTheory.PartitionPrinciple.Models.SymmetricNames.NamedSelection

/-! The incidence test is made with the child first. Transpose
the relation inside the model before applying the test. -/
namespace Material
open SymmetricTree
open Language Sets
universe u
variable {V : Type u} [Language V] [Sets V]


theorem transpose {a B r : V} (h : sub r (prod a B)) :
    ∃ w, ∀ i x, edge w x i ↔ edge r i x := by
  obtain ⟨w,_,v⟩ := graph B a (p:=fun x i => edge r i x)
    (fun x i => .edge (.param _) i x) (fun _ _ m => (product.mp (h _ m)).symm)
  exact ⟨w,fun i x => v x i⟩

end Material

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
open Material (Read Displays Entries el edge)
namespace Interpretation
universe u
variable {V : Type u} [Material.Language V] [Material.Sets V] [Material.Pairing V]
  {A : Dictionary} {F : labels N → κ → Bool} {d : Cone S.conditions}
  {B H r : V}

open Selection
variable {K : Type 1} {a l w : V} (u : S.Point κ)

omit [Capacity M] in
theorem nonempty (ord : Material.Indexing A K a l)
    (c : Displays A (L κ) (Atomic.child F) (el B))
    (h : Material.sub r (Material.Sets.prod a B))
    (k : ∀ i, i ∈ a → ∃ x, edge r i x)
    (flip : ∀ i x, edge w x i ↔ edge r i x) (v : Read (val (on F d) u) w) :
    ∀ j, ∃ b, incidence A (A K).code u F d j b := by
  intro j
  obtain ⟨i,m,b⟩ := ord.occurs j
  obtain ⟨x,f⟩ := k i m
  obtain ⟨y,l,z⟩ := c.only x (Material.product.mp (h _ f)).2
  exact ⟨⟨y,l⟩,(v.entry z b).mpr ((flip ..).mpr f)⟩

theorem offered [FitsRows M κ] (ord : Material.Indexing A K a l)
    (c : Displays A (L κ) (Atomic.child F) (el B))
    (h : Material.sub r (Material.Sets.prod a B))
    (k : ∀ i, i ∈ a → ∃ x, edge r i x)
    (flip : ∀ i x, edge w x i ↔ edge r i x) (v : Read (val (on F d) u) w)
    (real : (atoms S.ground κ).realized (marked F d) (on F d))
    (seen : ∃ p, d.seen p)
    (g : Uncovered.met u (Uncovered.numbered S κ A (A K).code) F d)
    (hs : symmetric M (N:=N) u) (z : met (input A (A K).code u) F d) :
    ∃ (q : S.conditions) (n : S.Point κ), symmetric M (N:=N) n ∧
      ∀ s t y : V, Material.Indexing A (Subtype (S.ground.has q)) s t →
        Read (val (on F d) n) y →
        ∃ p : V, Material.single p ∧
          ∀ i, i ∈ a → ∃ j x, j ∈ s ∧ edge p j x ∧ edge r i x := by
  obtain ⟨q,n,f,o,all⟩ := locate A (A K).code u real seen g hs z
    (nonempty u ord c h k flip v)
  refine ⟨q,n,f,?_⟩
  intro s t y idx m
  have b : Material.Internal V
      (A.pure (Many PUnit.{2} (Subtype (S.ground.has q)) κ) (values F q)) := ⟨y,m.change o⟩
  obtain ⟨p,l⟩ := b.list
  refine ⟨p,l.functional,?_⟩
  intro i e
  obtain ⟨j,vj⟩ := ord.only e
  obtain ⟨j',x,eq,inc⟩ := all j
  obtain ⟨j₀,m₀,t₀⟩ := idx.occurs j'
  obtain ⟨a',y',t',u',ep⟩ := l.listed j'
  cases t₀.unique t'
  rw [eq] at u'
  exact ⟨j₀,y',m₀,ep,(flip ..).mp ((v.entry u' vj).mp inc)⟩

end Interpretation
end Setup
end
end DiagramStage.Construction
open DiagramStage.Construction.Setup.Interpretation

#print axioms Material.transpose
#print axioms offered
