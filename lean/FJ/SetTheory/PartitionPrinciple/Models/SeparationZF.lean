import FJ.SetTheory.PartitionPrinciple.Models.SeparationListing
import FJ.SetTheory.PartitionPrinciple.Models.Interpretation.MatrixList

/-! Check the full schemas on the enumerated structure.
All parameters and bound variables are natural numbers. -/

namespace ChoiceProofs
open Material (Language Pairing Sets)
variable {V : Type 2} [Language V]


open SymmetricTree.Shelf (push)

def Formula.translate : {n : Nat} → Formula n → Material.Matrix n
  | _, .mem i j => .mem i j
  | _, .eq i j => .eq i j
  | _, .and p q => .both p.translate q.translate
  | _, .neg p => .neg p.translate
  | _, .ex p => .ex p.translate

namespace Listing
variable (d : Listing V) {n : Nat}

omit [Language V] in
theorem existsTag (p : V → Prop) : (∃ i, p (d.tag i)) ↔ ∃ x, p x := by
  refine ⟨fun ⟨_,h⟩ => ⟨_,h⟩,?_⟩
  rintro ⟨x,h⟩
  obtain ⟨i,rfl⟩ := d.surj x
  exact ⟨i,h⟩

omit [Language V] in
theorem extended (v : Fin n → Nat) (m : Nat) :
    d.tag ∘ extend v m = push (d.tag ∘ v) (d.tag m) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => simp only [Function.comp_apply,extend,push,Fin.cases_succ]

theorem truth (p : Formula n) (v : Fin n → Nat) :
    holds d.rel p v ↔ p.translate.eval (d.tag ∘ v) := by
  induction p with
  | mem i j => rfl
  | eq i j => exact ⟨congrArg d.tag,fun h => d.inj h⟩
  | and p q h k => exact and_congr (h _) (k _)
  | neg p h => exact not_congr (h _)
  | ex p h =>
    simp only [holds,Formula.translate,Material.Matrix.eval,h,d.extended]
    exact d.existsTag (fun x => p.translate.eval (push (d.tag ∘ v) x))

theorem one (p : Formula (n+1)) (v : Fin n → Nat) (x : Nat) :
    holds d.rel p (extend v x) ↔
      p.translate.eval (push (d.tag ∘ v) (d.tag x)) := by
  rw [d.truth,d.extended]

theorem two (p : Formula (n+2)) (v : Fin n → Nat) (x y : Nat) :
    holds d.rel p (extend (extend v x) y) ↔
      (Material.Task.mk n p.translate).instanceOf (d.tag ∘ v) (d.tag x) (d.tag y) := by
  rw [d.truth,d.extended,d.extended]
  rfl

theorem separate (h : Material.ZF V) (p : Formula (n+1)) (v : Fin n → Nat) (a : Nat) :
    ∃ b, ∀ x, d.rel x b ↔ d.rel x a ∧ holds d.rel p (extend v x) := by
  have t : Material.Formula Material.current
      (fun x => p.translate.eval (push (d.tag ∘ v) x)) := by
    apply Material.Matrix.definable
    intro i
    cases i using Fin.cases with
    | zero => exact .start
    | succ i =>
      simp only [push,Fin.cases_succ]
      exact .param _
  obtain ⟨b,l⟩ := h.separation t (d.tag a)
  obtain ⟨j,rfl⟩ := d.surj b
  exact ⟨j,fun x => (l _).trans (and_congr Iff.rfl (d.one p v x).symm)⟩

theorem replace (h : Material.ZF V) (p : Formula (n+2)) (v : Fin n → Nat) (a : Nat)
    (u : ∀ x, d.rel x a → ∀ y z, holds d.rel p (extend (extend v x) y) →
      holds d.rel p (extend (extend v x) z) → y = z) :
    ∃ b, ∀ y, d.rel y b ↔ ∃ x, d.rel x a ∧ holds d.rel p (extend (extend v x) y) := by
  let f := Material.Task.mk n p.translate
  have w : ∀ x, x ∈ d.tag a → ∀ y z, f.instanceOf (d.tag ∘ v) x y →
      f.instanceOf (d.tag ∘ v) x z → y = z := by
    intro x m y z k l
    obtain ⟨i,rfl⟩ := d.surj x
    obtain ⟨j,rfl⟩ := d.surj y
    obtain ⟨t,rfl⟩ := d.surj z
    exact congrArg d.tag (u i m j t ((d.two ..).mpr k) ((d.two ..).mpr l))
  obtain ⟨b,l⟩ := h.replacement (f.definable (d.tag ∘ v)) _ w
  obtain ⟨t,rfl⟩ := d.surj b
  refine ⟨t,fun y => (l (d.tag y)).trans ?_⟩
  constructor
  · rintro ⟨x,m,k⟩
    obtain ⟨i,rfl⟩ := d.surj x
    exact ⟨i,m,(d.two ..).mpr k⟩
  exact fun ⟨i,m,k⟩ => ⟨_,m,(d.two ..).mp k⟩

theorem zf (h : Material.ZF V) : ZF d.rel := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,fun _ => d.separate h,fun _ => d.replace h⟩
  · intro a b u
    apply d.inj
    apply h.ext
    intro x
    obtain ⟨i,rfl⟩ := d.surj x
    exact u i
  · obtain ⟨a,t⟩ := h.empty
    obtain ⟨j,rfl⟩ := d.surj a
    exact ⟨j,fun _ => t _⟩
  · intro i j
    obtain ⟨w,t⟩ := h.pair (d.tag i) (d.tag j)
    obtain ⟨k,rfl⟩ := d.surj w
    exact ⟨k,fun n => (t _).trans
      (or_congr ⟨fun e => d.inj e,congrArg _⟩ ⟨fun e => d.inj e,congrArg _⟩)⟩
  · intro a
    obtain ⟨b,t⟩ := h.union (d.tag a)
    obtain ⟨j,rfl⟩ := d.surj b
    exact ⟨j,fun x => (t _).trans (d.existsTag (fun y => y ∈ d.tag a ∧ d.tag x ∈ y)).symm⟩
  · intro a
    obtain ⟨b,t⟩ := h.power (d.tag a)
    obtain ⟨j,rfl⟩ := d.surj b
    refine ⟨j,fun x => (t _).trans ⟨fun s y => s _,?_⟩⟩
    intro s y
    obtain ⟨k,rfl⟩ := d.surj y
    exact s k
  · obtain ⟨a,⟨e,w,k⟩,v⟩ := h.infinity
    obtain ⟨i,rfl⟩ := d.surj a
    obtain ⟨j,rfl⟩ := d.surj e
    refine ⟨i,⟨j,w,fun _ => k _⟩,?_⟩
    intro x l
    obtain ⟨b,m,t⟩ := v _ l
    obtain ⟨r,rfl⟩ := d.surj b
    exact ⟨r,m,fun z => (t _).trans (or_congr Iff.rfl ⟨fun w => d.inj w,congrArg _⟩)⟩
  intro a u
  obtain ⟨i,w⟩ := u
  obtain ⟨v,k,t⟩ := h.foundation (d.tag a) ⟨d.tag i,w⟩
  obtain ⟨j,rfl⟩ := d.surj v
  exact ⟨j,k,fun _ => t _⟩
end Listing
end ChoiceProofs
#print axioms ChoiceProofs.Listing.zf
