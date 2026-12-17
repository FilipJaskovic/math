import FJ.SetTheory.PartitionPrinciple.Models.SymmetricNames.AtomicValues

/-! A set of dense requirements for the truth lemma for one atomic
formula. They are constructed recursively from the two names. We
never require the filter to meet all predicates of a new model. -/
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

def tests (d : Cone P) (A : P → Prop) := ∃ p, d.seen p ∧ (A p ∨ forbidden A p)
def reads (d : Cone P) (v : Value P) := ∃ p, d.seen p ∧ v.holds p
def readGuard (d : Cone P) (s : Option C) := ∃ p, d.seen p ∧ R.live p s
def realized (d : Cone P) (on : C → Prop) :=
  ∀ s, Name.enabled on s ↔ R.readGuard d s

def testAt (A : P → Prop) (p : P) := A p ∨ forbidden A p

theorem dense_test (p : P) (A : P → Prop) : DenseHere p (testAt A) := by
  intro q _
  by_cases h : ∃ r, q ≤ r ∧ A r
  · obtain ⟨r,k,u⟩ := h
    exact ⟨r,k,.inl u⟩
  exact ⟨q,Order.rfl,.inr (fun _ l f => h ⟨_,l,f⟩)⟩

theorem tests.hit (t : tests d A) (h : d.seen p) (a : DenseHere p A) :
    ∃ q, d.seen q ∧ A q := by
  obtain ⟨r,u,b|b⟩ := t
  · exact ⟨r,u,b⟩
  obtain ⟨s,_,l,k⟩ := d.common _ _ h u
  obtain ⟨v,g,m⟩ := a _ l
  exact (b _ (trans k g) m).elim

theorem eq_half
    (c : R.realized d on) (h : d.seen p)
    (w : ∀ r, p ≤ r → ¬R.fault a b e r)
    (k : ∀ i, tests d (R.find b (e i)))
    (ih : ∀ i j, reads d (e i j) → Name.val on (x i) ≈ₜ Name.val on (y j)) :
    ∀ i, Name.enabled on (a i) →
      ∃ j, Name.enabled on (b j) ∧ Name.val on (x i) ≈ₜ Name.val on (y j) := by
  intro i t
  obtain ⟨r,v,l⟩ := (c _).mp t
  obtain ⟨s,z,m,n⟩ := d.common _ _ h v
  have f : DenseHere s (R.find b (e i)) := by
    intro u g
    apply Classical.byContradiction
    intro bad
    exact w u (trans m g) ⟨i,R.up (trans n g) l,fun t a b => bad ⟨t,a,b⟩⟩
  obtain ⟨u,a,j,o,r⟩ := (k i).hit z f
  exact ⟨j,(c _).mpr ⟨_,a,o⟩,ih i j ⟨_,a,r⟩⟩

theorem no_fault
    (c : R.realized d on) (h : d.seen p)
    (same : Name.val on (node ι a x) ≈ₜ Name.val on (node α b y))
    (ih : ∀ i j, Name.val on (x i) ≈ₜ Name.val on (y j) → reads d (e i j)) :
    ¬R.fault a b e p := by
  rintro ⟨i,k,bad⟩
  have h₀ := (c _).mpr ⟨_,h,k⟩
  obtain ⟨⟨j,w⟩,_,m⟩ := (matching.mp same).1 ⟨i,h₀⟩
  obtain ⟨q,g,l⟩ := (c _).mp w
  obtain ⟨r,t,f⟩ := ih i j m
  obtain ⟨u,b,v,s⟩ := d.common _ _ g t
  obtain ⟨z,_,e₁,e₂⟩ := d.common _ _ h b
  exact bad z e₁ ⟨j,R.up (trans v e₂) l,(e i j).stronger (trans s e₂) f⟩

theorem both_halves
    (c : R.realized d on)
    (m : tests d (R.mismatch a b e))
    (k : ∀ i, tests d (R.find b (e i)))
    (l : ∀ j, tests d (R.find a (fun i => e i j)))
    (ih : ∀ i j, reads d (e i j) ↔ Name.val on (x i) ≈ₜ Name.val on (y j)) :
    (∃ p, d.seen p ∧ forbidden (R.mismatch a b e) p) ↔
      Name.val on (node ι a x) ≈ₜ Name.val on (node α b y) := by
  constructor
  · rintro ⟨p,u,v⟩
    apply matching.mpr
    constructor
    · rintro ⟨i,r⟩
      obtain ⟨j,s,t⟩ := R.eq_half (e:=e) c u
        (fun _ h b => v _ h (.inl b)) k (fun i j => (ih i j).mp) i r
      exact ⟨⟨j,s⟩,rfl,t⟩
    rintro ⟨j,r⟩
    obtain ⟨i,s,t⟩ := R.eq_half (e:=fun j i => e i j) c u
      (fun _ h b => v _ h (.inr b)) l (fun j i a => ((ih i j).mp a).symm) j r
    exact ⟨⟨i,s⟩,rfl,t.symm⟩
  intro same
  obtain ⟨p,h,r|t⟩ := m
  · rcases r with r|r
    · exact (R.no_fault c h same (fun i j => (ih i j).mpr) r).elim
    exact (R.no_fault (e:=fun j i => e i j) c h same.symm
      (fun j i u => (ih i j).mpr u.symm) r).elim
  exact ⟨p,h,t⟩

end Basis
end
end SymmetricTree
#print axioms SymmetricTree.Basis.both_halves
