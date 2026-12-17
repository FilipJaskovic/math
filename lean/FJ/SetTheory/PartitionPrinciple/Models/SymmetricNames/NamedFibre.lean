import FJ.SetTheory.PartitionPrinciple.Models.SymmetricNames.SingleParent

/-! Pass from three fixed clause sets to hereditarily symmetric
graphs on labels, including the actual inverse image of one parent. -/

namespace DiagramStage.Construction
open LiftedProbe (Order)
open HorizontalProbe (Monoid)
open DiagramStage.System (source endpt root)
open DiagramForcing DiagramSelection LocalClasses
open Ground (Above)
noncomputable section

variable {M N κ : Type 1} [Index M] [Capacity M]

open Ground
namespace Setup
variable {S : Setup M N} {j : labels N} {c : Bits (labels N) κ} {p : S.conditions}

open ProductName SymmetricTree Tree
namespace AtParent
variable (b : AtParent S j c p)
  (s t : b.fromOne) (w : b.fromPair) (A : Dictionary)
  {d : Cone S.conditions} {F : labels N → κ → Bool}


def single (s : b.fromOne) : S.Point κ :=
  A.name (Gph (L κ) κ) (graph label (b.table s))

def double : S.Point κ :=
  A.name (Gph (Two κ) κ) (graph ProductName.two (b.table w))

include p in
theorem all : ∀ i, ∃ r, S.ground.has r i := by
  intro i
  obtain ⟨r,_,_,v⟩ := ParentGraph.dense S i p p Order.rfl
  exact ⟨r,v⟩

theorem one_HS : symmetric M (N:=N) (b.single A s) :=
  supportsTyped (S:=S) A _ (single_HS b.data.pos.fix (all (p:=p))
    (allFixers _) s)

theorem two_HS : symmetric M (N:=N) (b.double w A) :=
  supportsTyped (S:=S) A _ (pair_HS b.data.pos.fix (all (p:=p))
    (allFixers _) w)

def parentSet (F : labels N → κ → Bool) (d : Cone S.conditions) :=
  (ProductName.S κ).eval (on F d) (ParentGraph.side S κ true)

def over (F : labels N → κ → Bool) (d : Cone S.conditions) (j : labels N) :=
  fun u : κ → Prop => relation F d (ParentGraph.graph S κ) u (reads F j)

def oneR (F : labels N → κ → Bool) (d : Cone S.conditions)
    (s : b.fromOne) : (κ → Prop) → (κ → Prop) → Prop :=
  relation F d (graph label (b.table s))

def twoR (F : labels N → κ → Bool) (d : Cone S.conditions) :
    (κ → Prop) × (κ → Prop) → (κ → Prop) → Prop :=
  relation F d (graph ProductName.two (b.table w))

open Assemble
theorem evaluate (seen : d.seen b.q) (meet : ParentGraph.covered S d)
    (fi : Function.Injective F) (e : b.verified s t w F) :
    Injects (parentSet F d) (over F d j) (b.oneR F d s) ∧
    Injects (over F d j) (parentSet F d) (b.oneR F d t) ∧
    Injects (Visible.both _ (parentSet F d)) (parentSet F d) (b.twoR w F d) := by
  have l : ∃ r, d.seen r := ⟨_,seen⟩
  have cover : ∀ i, ∃ r, (d.above b.q).seen r ∧ r.val.contains i := by
    intro i
    obtain ⟨p,u,k,_,f⟩ := meet b.q seen i
    exact ⟨⟨p,k⟩,u,f⟩
  let has := fun r : Above b.q => r.val.contains
  let Y := fun i : labels N => i.1 = true
  have up : Visible.closed has := fun _ _ h i u => Tile.subset h i u
  have x := Visible.fibre (d.above b.q) (reads F) (injective fi) has cover Y
    (fun r => r.val.Edge) j (active:=active b.marks F) (S:=b.table s) (T:=b.table t)
    e.1 e.2.1
  have z := Visible.square (d.above b.q) (reads F) (injective fi) has cover Y up
    (active:=active b.marks F) (T:=b.table w) e.2.2
  unfold parentSet over oneR twoR
  erw [ParentGraph.side_eval true l,ParentGraph.graph_eval (F:=F) _ seen,
    single_value (b.table s) l,single_value (b.table t) l,pair_value (b.table w) l]
  exact ⟨x.1,x.2,z⟩


theorem actual (seen : d.seen b.q) (meet : ParentGraph.covered S d)
    (fi : Function.Injective F) (e : b.verified s t w F) :
    ∃ (f g : (κ → Prop) → (κ → Prop) → Prop)
      (h : (κ → Prop) × (κ → Prop) → (κ → Prop) → Prop),
      Name.val (on F d) (b.single A s) ≈ₜ A.pure (Gph (L κ) κ) (fun z => f z.1 z.2) ∧
      Name.val (on F d) (b.single A t) ≈ₜ A.pure (Gph (L κ) κ) (fun z => g z.1 z.2) ∧
      Name.val (on F d) (b.double w A) ≈ₜ A.pure (Gph (Two κ) κ) (fun z => h z.1 z.2) ∧
      Injects (parentSet F d) (over F d j) f ∧
      Injects (over F d j) (parentSet F d) g ∧
      Injects (Visible.both _ (parentSet F d)) (parentSet F d) h := by
  exact ⟨_,_,_,A.evaluate _ _ _,A.evaluate _ _ _,A.evaluate _ _ _,
    b.evaluate s t w seen meet fi e⟩
end AtParent
end Setup

namespace Ordinals
open Setup SymmetricTree

theorem initialFibre (A : Dictionary) {j : labels Labels} (side : j.1 = true)
    (c : Bits (labels Labels) RowLength) (p : S.conditions) :
    ∃ b : AtParent S j c p, p ≤ b.q ∧ b.a.bits = c ∧ Nonempty (Rules b.data) ∧
      (∀ s, symmetric CodeSize (N:=Labels) (b.single A s)) ∧
      ∀ w, symmetric CodeSize (N:=Labels) (b.double w A) := by
  obtain ⟨b⟩ := S.prepareParent side length c p
  exact ⟨b,b.later,b.bits,⟨orders _⟩,fun s => b.one_HS s A,fun w => b.two_HS w A⟩

end Ordinals
end
end DiagramStage.Construction
open DiagramStage.Construction
#print axioms Setup.AtParent.actual
#print axioms Ordinals.initialFibre
