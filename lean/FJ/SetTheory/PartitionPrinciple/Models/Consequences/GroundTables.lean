import FJ.SetTheory.PartitionPrinciple.Models.Consequences.LabelSets
import FJ.SetTheory.PartitionPrinciple.Cardinals.PowerRows

/-! Read ground relations on the two lists of ordinal labels. In particular,
the ground power set still indexes distinct subsets after selection. -/
namespace DiagramStage.Construction
open LiftedProbe (Order)
open HorizontalProbe (Monoid)
open DiagramStage.System (source endpt root)
open DiagramForcing DiagramSelection LocalClasses
open Ground (Above)
noncomputable section

variable [ArraySize] {μ N : Type 1} [DiagramStage.Index μ] [Columns μ]

open CountableGround.Closure
namespace Setup
variable {S : Setup μ N}
namespace Suborder

namespace Frame
variable {R : Frame S}

open CountableGround Event SymmetricTree Tree Name Event.Stage
open ProductName SymmetricTree.Stock
variable {e : State R.D R.I} {p q : R.D} {i j : R.I}

open Material Material.Cardinals
open Material.Language (pair pair_eq)
namespace Old
variable {A B L : Type 1}

def carrier (h : Good R e) (A : Type 1) := h.read.see (numbers R.C A)

def tableName (R : Frame S) (u : A → B → Prop) : R.Point :=
  Event.Stage.graph (fun i : A × B => u i.1 i.2) (fun _ => none)
    (fun i : A × B => digit i.1) (fun i : A × B => digit i.2)

theorem availableTable (R : Frame S) (u : A → B → Prop) : R.names.old (tableName R u) := by
  constructor
  · exact ⟨[],fun g _ => swapGraph (a:=id) (g:=g) (U:=fun i : A × B => u i.1 i.2)
      (s:=fun _ => none) (x:=fun i : A × B => digit (C:=R.C) i.1) (y:=fun i : A × B => digit i.2)
      (fun i s => ⟨s,rfl,move_constant g (ordinal i.1),move_constant g (ordinal i.2)⟩)
      (fun i s => ⟨i,s,rfl⟩)⟩
  exact fun _ => HS_pair _ (HS_constant _ _) (HS_constant _ _)

structure Grid (R : Frame S) (u : A → B → Prop) (e : State R.D R.I) : Prop where
  left : ListTest R.C A e
  right : ListTest R.C B e
  split : combo e A B
  cells : Available (fun i : A × B => u i.1 i.2) (fun _ => none)
    (fun i : A × B => digit (C:=R.C) i.1) (fun i : A × B => digit i.2) e

theorem grid (R : Frame S) (u : A → B → Prop) : Possible (Grid R u) := by
  apply ((listTest R.C A).and ((listTest R.C B).and ((Event.Stage.combine A B).and
    (Event.Stage.available (fun i : A × B => u i.1 i.2) (fun _ => none)
      (fun i : A × B => digit (C:=R.C) i.1) (fun i : A × B => digit i.2))))).map
  exact fun _ ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩

theorem Grid.read {u : A → B → Prop} (v : Grid R u e) (h : Good R e) {a : A} {b : B}
    (x : has e a) (y : has e b) :
    edge (h.read.see (tableName R u)) (h.read.num a) (h.read.num b) ↔ u a b := by
  refine (h.read.edges v.cells (availableTable R u) _ _).trans ?_
  constructor
  · rintro ⟨⟨i,j⟩,t,w,_,r,s⟩
    obtain ⟨k,l⟩ := (v.split _ _).mp t
    rw [h.read.num_inj v.left.toDigits x k r,h.read.num_inj v.right.toDigits y l s]
    exact w
  exact fun w => ⟨(a,b),(v.split ..).mpr ⟨x,y⟩,w,trivial,rfl,rfl⟩

theorem subsets (R : Frame S) (L : Type 1) : Possible (fun e => ∀ h : Good R e,
    ∀ [Sets (R.V e)] [Base (R.V e)], carrier h (L → Prop) ≼ Sets.power (carrier h L)) := by
  have separate (f g : L → Prop) : f ≠ g → ∃ i, ¬(f i ↔ g i) := by
    intro n
    exact Classical.byContradiction fun w => n (funext fun i =>
      propext (Classical.byContradiction fun c => w ⟨i,c⟩))
  have t := Possible.each (D:=R.D) (I:=R.I) fun f : L → Prop =>
    Possible.each fun g : L → Prop =>
      Possible.given fun u : f ≠ g => Possible.choose (separate f g u)
  apply ((grid R (fun (f : L → Prop) i => f i)).and t).map
  rintro e ⟨b,k⟩ h _ _
  apply (powerRows ..).mpr
  refine ⟨h.read.see (tableName R (fun (f : L → Prop) i => f i)),?_⟩
  intro x y d s r
  obtain ⟨f,a,rfl⟩ := (h.read.hasNumber b.left _).mp d
  obtain ⟨g,l,rfl⟩ := (h.read.hasNumber b.left _).mp s
  apply congrArg h.read.num
  apply Classical.byContradiction
  intro n
  obtain ⟨i,v,w⟩ := k f a g l n
  exact w ((b.read h a v).symm.trans ((r _ ((h.read.hasNumber b.right _).mpr
    ⟨i,v,rfl⟩)).trans (b.read h l v)))

/-- Transport a ground injection on an arbitrary part of a list of digits. -/
theorem translate (R : Frame S) {P : A → Prop} (b : Size B (Subtype P)) :
    Possible (fun e => ∀ h : Good R e, ∀ [Sets (R.V e)], ∀ X : R.V e,
      (∀ z, z ∈ X → ∃ a, has e a ∧ P a ∧ z = h.read.num a) → X ≼ carrier h B) := by
  obtain ⟨f,u⟩ := b
  let r (a : A) (j : B) := ∃ k : P a, f ⟨a,k⟩ = j
  have t := Possible.each (D:=R.D) (I:=R.I) fun a : A =>
    Possible.given fun w : P a => Possible.choose (L:=r a) ⟨_,w,rfl⟩
  apply ((grid R r).and t).map
  rintro e ⟨v,k⟩ h _ X m
  let F := h.read.see (tableName R r)
  obtain ⟨g,s,l⟩ := formTable X (carrier h B) (p:=edge F) (fun i j => .edge (.param _) i j)
  have a {x y : R.V e} (w : edge g x y) :
      ∃ i : Subtype P, has e i.val ∧ has e (f i) ∧ x = h.read.num i.val ∧ y = h.read.num (f i) := by
    obtain ⟨d,j,o⟩ := (l ..).mp w
    obtain ⟨i,c,_,rfl⟩ := m x d
    obtain ⟨z,p,rfl⟩ := (h.read.hasNumber v.right _).mp j
    obtain ⟨b,rfl⟩ := (v.read h c p).mp o
    exact ⟨⟨i,b⟩,c,p,rfl,rfl⟩
  refine ⟨g,s,⟨⟨?_,fun _ _ w => ((l ..).mp w).2.1,?_⟩,?_⟩⟩
  · intro x
    refine ⟨fun z => ?_,fun ⟨_,w⟩ => ((l ..).mp w).1⟩
    obtain ⟨i,c,d,rfl⟩ := m x z
    obtain ⟨_,w,l'⟩ := k i c d
    exact ⟨_,(l ..).mpr ⟨z,(h.read.hasNumber v.right _).mpr ⟨_,w,rfl⟩,
      (v.read h c w).mpr l'⟩⟩
  · intro x y z p q
    obtain ⟨i,c,_,rfl,rfl⟩ := a p
    obtain ⟨j,d,_,o,rfl⟩ := a q
    rw [show i = j from Subtype.ext (h.read.num_inj v.left.toDigits c d o)]
  intro x y z p q
  obtain ⟨i,_,c,rfl,rfl⟩ := a p
  obtain ⟨j,_,d,rfl,o⟩ := a q
  rw [u (h.read.num_inj v.right.toDigits c d o)]

end Old

end Frame
end Suborder
end Setup
end
end DiagramStage.Construction
