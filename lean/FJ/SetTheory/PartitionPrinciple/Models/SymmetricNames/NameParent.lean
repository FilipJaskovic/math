import FJ.SetTheory.PartitionPrinciple.Models.SymmetricNames.ReadMembership
import FJ.SetTheory.PartitionPrinciple.Forcing.LocalClasses.Witness

/-! Global names for the two sorts and the parent function. -/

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

open ProductName
namespace ParentGraph
variable (S : Setup M N) (κ : Type 1)

def side (b : Bool) : (ProductName.S κ).Raw (S.Forcing κ) :=
  (L κ).build (S.pureDiagram κ) (fun _ (i : labels N) => i.1 = b) label

def points (z : labels N × labels N) : (Two κ).Raw (S.Forcing κ) :=
  (label z.1,label z.2)

def graph : (Gph (L κ) κ).Raw (S.Forcing κ) :=
  (Two κ).build (S.pureDiagram κ) (fun p z => p.Edge z.1 z.2) (points S κ)

variable {S κ} (q : S.conditions)
  (covers : ∀ i, ∃ p : S.conditions, p.contains i)

omit [Capacity M] in
theorem shift (p : S.conditions) (g : permutations N) :
    S.pureDiagram κ (g • p) = g • S.pureDiagram κ p := rfl

include q covers
theorem side_HS (A : Dictionary) (b : Bool) :
    symmetric M (N:=N) (A.name (ProductName.S κ) (side S κ b)) := by
  apply supportsTyped (S:=S)
  refine Form.build_HS _ (r:=q) ?_ (fun _ i _ => label_HS (J:=S.ground) (covers i))
  have go (g : permutations N) (p : S.conditions) (i : labels N) (h : i.1 = b) :
      ∃ p', ∃ (j : labels N), S.pureDiagram κ p' = g • S.pureDiagram κ p ∧ j.1 = b ∧
        label (D:=S.conditions) (κ:=κ) j = (L κ).shift g (label i) := by
    exact ⟨g • p,g • i,shift _ _,(Atomic.sort_move g i).trans h,(label_shift _ _).symm⟩
  exact fun g _ => Form.build_fixed g (go g) (go _)

theorem graph_HS (A : Dictionary) :
    symmetric M (N:=N) (A.name (Gph (L κ) κ) (graph S κ)) := by
  apply supportsTyped (S:=S)
  refine Form.build_HS _ (r:=q) ?_ (fun _ i _ =>
    ⟨label_HS (J:=S.ground) (covers i.1),label_HS (J:=S.ground) (covers i.2)⟩)
  have go (g : permutations N) (p : S.conditions) (z : labels N × labels N) (h : p.Edge z.1 z.2) :
      ∃ p', ∃ (z' : labels N × labels N), S.pureDiagram κ p' = g • S.pureDiagram κ p ∧ p'.Edge z'.1 z'.2 ∧
        points S κ z' = (Two κ).shift g (points S κ z) := by
    exact ⟨g • p,(g • z.1,g • z.2),shift _ _,Tile.moveEdge g h,
      Prod.ext (label_shift _ _).symm (label_shift _ _).symm⟩
  exact fun g _ => Form.build_fixed g (go g) (go _)


omit q covers
variable {d : Cone S.conditions} {F : labels N → κ → Bool}

omit [Capacity M] in
theorem side_eval (b : Bool) (seen : ∃ p, d.seen p) :
    (ProductName.S κ).eval (on F d) (side S κ b) =
      Assemble.image (fun i => i.1 = b) (reads F) := by
  funext u
  apply propext
  refine Form.build_eval _ _ |>.trans ?_
  constructor
  · rintro ⟨p,i,h,l,t⟩
    exact ⟨i,l,(label_eval seen i).symm.trans t⟩
  rintro ⟨i,l,rfl⟩
  obtain ⟨p,h⟩ := seen
  exact ⟨p,i,⟨fun _ _ _ t => t.elim,h⟩,l,label_eval ⟨p,h⟩ i⟩

omit [Capacity M] in
theorem graph_eval (q : S.conditions) (h : d.seen q) :
    relation F d (graph S κ) =
      Visible.child (d.above q) (reads F) (fun p => p.val.Edge) := by
  have t : ∃ p, d.seen p := ⟨_,h⟩
  funext u v
  apply propext
  refine Form.build_eval _ _ |>.trans ?_
  constructor
  · rintro ⟨p,⟨i,j⟩,hp,f,k⟩
    obtain ⟨r,l,e,b⟩ := d.common p q hp.2 h
    exact ⟨⟨r,b⟩,i,j,l,f.later e,
      (label_eval t i).symm.trans (congrArg Prod.fst k),
      (label_eval t j).symm.trans (congrArg Prod.snd k)⟩
  rintro ⟨p,i,j,l,f,rfl,rfl⟩
  exact ⟨p.val,(i,j),⟨fun _ _ _ e => e.elim,l⟩,f,Prod.ext (label_eval t i) (label_eval t j)⟩

def covered (S : Setup M N) (d : Cone S.conditions) :=
  ∀ q, d.seen q → ∀ i, ∃ p, d.seen p ∧ q ≤ p ∧ p.Full ∧ p.contains i

theorem dense (S : Setup M N) (i : labels N) (p : S.conditions) :
    DenseHere p (fun r => r.Full ∧ r.contains i) := by
  intro r _
  obtain ⟨t,u,k,_,v⟩ := S.wide r (emptyBits _ M) (some i)
  exact ⟨t,u,k,v i rfl⟩

omit [Capacity M] in
theorem onto (q : S.conditions) (h : d.seen q) (fi : Function.Injective F) (meet : covered S d) :
    Assemble.OntoRows (A:=κ → Prop) ((ProductName.S κ).eval (on F d) (side S κ false))
      ((ProductName.S κ).eval (on F d) (side S κ true)) (relation F d (graph S κ)) := by
  erw [side_eval false ⟨q,h⟩,side_eval true ⟨q,h⟩,graph_eval (F:=F) q h]
  apply Ground.parentsOnto _ _ (injective fi)
  intro i
  obtain ⟨p,u,k,l,f⟩ := meet q h i
  exact ⟨⟨p,k⟩,u,l,f⟩

theorem picture (A : Dictionary) (q : S.conditions) (h : d.seen q)
    (fi : Function.Injective F) (meet : covered S d) :
    ∃ (B H : (κ → Prop) → Prop) (R : (κ → Prop) → (κ → Prop) → Prop),
      Assemble.OntoRows B H R ∧
      (∀ b, symmetric M (N:=N) (A.name (ProductName.S κ) (side S κ b))) ∧
      symmetric M (N:=N) (A.name (Gph (L κ) κ) (graph S κ)) ∧
      Name.val (on F d) (A.name (ProductName.S κ) (side S κ false)) ≈ₜ
        A.pure (ProductName.S κ) B ∧
      Name.val (on F d) (A.name (ProductName.S κ) (side S κ true)) ≈ₜ
        A.pure (ProductName.S κ) H ∧
      Name.val (on F d) (A.name (Gph (L κ) κ) (graph S κ)) ≈ₜ
        A.pure (Gph (L κ) κ) (fun p => R p.1 p.2) := by
  have all : ∀ i, ∃ p : S.conditions, p.contains i := by
    intro i
    obtain ⟨p,_,_,l⟩ := dense S i q q Order.rfl
    exact ⟨_,l⟩
  exact ⟨_,_,_,onto q h fi meet,side_HS q all A,graph_HS q all A,
    A.evaluate _ _ _,A.evaluate _ _ _,A.evaluate _ _ _⟩

end ParentGraph
end Setup
end
end DiagramStage.Construction
open DiagramStage.Construction.Setup.ParentGraph
#print axioms dense
#print axioms picture
