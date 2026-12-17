import FJ.SetTheory.PartitionPrinciple.Models.SymmetricNames.WorldSyntax
import FJ.SetTheory.PartitionPrinciple.Models.SymmetricNames.WorldCuts

/-! Truth for finite formulas with parameters in the stock.
For an existential claim record conditions already specifying
a witness. These predicates need not be regular. Negation uses
the dense yes-or-no test for the preceding predicate. -/
namespace SymmetricTree
open Tree Name
noncomputable section
variable {C : Type 1}
namespace Shelf
variable {S : Shelf C} {on : C → Prop}

open DiagramForcing LocalClasses
open LiftedProbe (Order)
variable {P ι α : Type 1} [Order P] {R : Basis P C} {d : Cone P} {m : P → C}
  {s : ι → Option C} {x : ι → Name C} {t : α → Option C} {y : α → Name C}

variable {n : Nat}

namespace Ask

def force (R : Basis P C) : {n : Nat} → Ask S n → (Fin n → S.Old) → P → Prop
  | _,mem x y,v,p => (R.mem (x.name v).val (y.name v).val).holds p
  | _,eq x y,v,p => (R.eq (x.name v).val (y.name v).val).holds p
  | _,both f g,v,p => force R f v p ∧ force R g v p
  | _,neg f,v,p => Basis.forbidden (force R f v) p
  | _,ex f,v,p => ∃ a : S.Old, force R f (push v a) p

theorem up (f : Ask S n) {v : Fin n → S.Old} {p q : P}
    (t : p ≤ q) (h : f.force R v p) : f.force R v q := by
  induction f with
  | mem x y => exact (R.mem _ _).stronger t h
  | eq x y => exact (R.eq _ _).stronger t h
  | both _ _ k l => exact ⟨k h.1,l h.2⟩
  | neg => exact fun _ w => h _ (Order.trans t w)
  | ex _ k =>
    obtain ⟨a,e⟩ := h
    exact ⟨a,k e⟩

def decided (S : Shelf C) (R : Basis P C) (d : Cone P) :=
  ∀ {n : Nat} (f : Ask S n) (v : Fin n → S.Old), Basis.tests d (f.force R v)

theorem truth (a : Observed S R m d on) (z : decided S R d) (f : Ask S n)
    (v : Fin n → S.Old) : (∃ p, d.seen p ∧ f.force R v p) ↔ f.holds (env on v) := by
  induction f with
  | mem x y =>
    rw [holds,x.actual,y.actual]
    exact a.mem (x.name v).property (y.name v).property
  | eq x y =>
    rw [holds,x.actual,y.actual]
    exact (a.eq (x.name v).property (y.name v).property).trans
      (same _ _).symm
  | both f g k l =>
    rw [holds,← k,← l]
    constructor
    · rintro ⟨p,t,u,w⟩
      exact ⟨⟨p,t,u⟩,⟨p,t,w⟩⟩
    rintro ⟨⟨p,t,u⟩,⟨q,s,w⟩⟩
    obtain ⟨r,b,j,h⟩ := d.common _ _ t s
    exact ⟨r,b,f.up j u,g.up h w⟩
  | neg f k =>
    rw [holds,← k]
    constructor
    · rintro ⟨p,t,u⟩ ⟨q,s,w⟩
      obtain ⟨r,_,j,h⟩ := d.common _ _ t s
      exact u r j (f.up h w)
    intro b
    obtain ⟨p,t,u|w⟩ := z f v
    · exact (b ⟨p,t,u⟩).elim
    exact ⟨p,t,w⟩
  | ex f k =>
    rw [holds]
    constructor
    · rintro ⟨p,t,b,w⟩
      exact ⟨interpret on b,env_push v b ▸ (k (push v b)).mp ⟨p,t,w⟩⟩
    rintro ⟨b,u⟩
    induction b using byName with | m x h =>
    obtain ⟨p,t,w⟩ := (k (push v ⟨x,h⟩)).mpr (by rw [env_push]; exact u)
    exact ⟨p,t,⟨x,h⟩,w⟩

end Ask
end Shelf
end
end SymmetricTree

#print axioms SymmetricTree.Shelf.Ask.truth
