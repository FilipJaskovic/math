import FJ.SetTheory.PartitionPrinciple.Models.SymmetricNames.AtomicTests

/-! Atomic truth at a filter meeting the explicit tests. Every
test gives a dense requirement by Basis.dense_test. -/
namespace SymmetricTree
open DiagramForcing DiagramSelection LocalClasses
open LiftedProbe (Order)
open LiftedProbe.Order (trans)
open Tree
noncomputable section

variable {P C G ι α : Type 1} [Order P]

namespace Basis
variable (R : Basis P C) {a : ι → Option C} {b : α → Option C}
  {x : ι → Name C} {y : α → Name C} {w z : Name C}
  {p q r : P} {A : P → Prop} {e : ι → α → Value P}

variable {d : Cone P} {on : C → Prop}


def eqProbes (R : Basis P C) : Name C → Name C → (P → Prop) → Prop
  | node _ a x, node _ b y, A =>
    let k := fun i j => R.eq (x i) (y j)
    A = R.mismatch a b k ∨
      (∃ i, A = R.find b (k i)) ∨ (∃ j, A = R.find a (fun i => k i j)) ∨
      (∃ i j, R.eqProbes (x i) (y j) A)
termination_by structural w _ _ => w

def memProbes (w : Name C) : Name C → (P → Prop) → Prop
  | node _ b y, A =>
    A = R.find b (fun j => R.eq w (y j)) ∨ (∃ j, R.eqProbes w (y j) A)

def EqTest (d : Cone P) (w z : Name C) := ∀ A, R.eqProbes w z A → tests d A
def MemTest (d : Cone P) (w z : Name C) := ∀ A, R.memProbes w z A → tests d A

theorem eq_truth (c : R.realized d on) (h : R.EqTest d w z) :
    reads d (R.eq w z) ↔ Name.val on w ≈ₜ Name.val on z := by
  induction w generalizing z with
  | node ι a x ih =>
    cases z with
    | node α b y =>
      let k := fun i j => R.eq (x i) (y j)
      apply R.both_halves (e:=k) c
      · exact h _ (.inl rfl)
      · exact fun i => h _ (.inr (.inl ⟨i,rfl⟩))
      · exact fun j => h _ (.inr (.inr (.inl ⟨j,rfl⟩)))
      exact fun i j => ih i (fun A g => h A (.inr (.inr (.inr ⟨i,j,g⟩))))

theorem mem_truth (c : R.realized d on) (h : R.MemTest d w z) :
    reads d (R.mem w z) ↔ Member (Name.val on w) (Name.val on z) := by
  cases z with
  | node α b y =>
    have k (j : α) := R.eq_truth (w:=w) (z:=y j) c (fun A a => h A (.inr ⟨j,a⟩))
    constructor
    · rintro ⟨p,l,t⟩
      obtain ⟨u,v,j,f,s⟩ := (h _ (.inl rfl)).hit l t
      exact ⟨⟨j,(c _).mpr ⟨_,v,f⟩⟩,(k j).mp ⟨_,v,s⟩⟩
    rintro ⟨⟨j,e⟩,q⟩
    obtain ⟨p,a,f⟩ := (c _).mp e
    obtain ⟨r,g,o⟩ := (k j).mpr q
    obtain ⟨u,v,l,m⟩ := d.common _ _ a g
    exact ⟨u,v,R.mem_hit j (R.up l f) ((R.eq _ _).stronger m o)⟩

end Basis
end
end SymmetricTree
#print axioms SymmetricTree.Basis.eq_truth
#print axioms SymmetricTree.Basis.mem_truth
