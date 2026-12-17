import FJ.SetTheory.PartitionPrinciple.Models.SymmetricNames.NameCatalogue

/-! Evaluate the tests for arbitrary finite formulas on indices.
For the existential clause it suffices to search X. No quantifier
over surrounding tree presentations occurs in this computation. -/
namespace SymmetricTree
open Tree Name
open DiagramForcing LocalClasses
open LiftedProbe (Order)
noncomputable section
variable {C X : Type 1}
namespace Catalogue

variable (B : Catalogue C X)
variable {P ι α : Type 1} [Order P] {R : Basis P C} {d : Cone P} {m : P → C}
  {s : ι → Option C} {x : ι → Name C} {t : α → Option C} {y : α → Name C}
  {n : Nat} {a b : X} {r w : Name C}



inductive Word (X : Type 1) (n : Nat) : Type 1 where
  | lit : X → Word X n
  | var : Fin n → Word X n
  | tuple : Word X n → Word X n → Word X n

inductive Test (X : Type 1) : Nat → Type 1 where
  | mem {n : Nat} : Word X n → Word X n → Test X n
  | eq {n : Nat} : Word X n → Word X n → Test X n
  | both {n : Nat} : Test X n → Test X n → Test X n
  | neg {n : Nat} : Test X n → Test X n
  | ex {n : Nat} : Test X (n+1) → Test X n

def term (v : Fin n → X) : Word X n → X
  | .lit a => a
  | .var i => v i
  | .tuple u w => B.pair (term v u) (term v w)

def check (R : Basis P C) : {n : Nat} → Test X n → (Fin n → X) → P → Prop
  | _,.mem u w,v,p => (R.mem (B.tree (B.term v u)) (B.tree (B.term v w))).holds p
  | _,.eq u w,v,p => (R.eq (B.tree (B.term v u)) (B.tree (B.term v w))).holds p
  | _,.both f g,v,p => check R f v p ∧ check R g v p
  | _,.neg f,v,p => Basis.forbidden (check R f v) p
  | _,.ex f,v,p => ∃ a, check R f (add v a) p

def word : Shelf.Expr B.shelf n → Word X n
  | .lit a => .lit (B.key a)
  | .var i => .var i
  | .tuple u w => .tuple (word u) (word w)

def test : {n : Nat} → Shelf.Ask B.shelf n → Test X n
  | _,.mem u w => .mem (B.word u) (B.word w)
  | _,.eq u w => .eq (B.word u) (B.word w)
  | _,.both f g => .both (test f) (test g)
  | _,.neg f => .neg (test f)
  | _,.ex f => .ex (test f)

variable {B} {v : Fin n → B.shelf.Old} {e : Fin n → X}

theorem align (u : Shelf.Expr B.shelf n) (l : related v e) :
    (u.name v).val ≈ₜ B.tree (B.term e (B.word u)) := by
  induction u with
  | lit a => exact B.keyEq _
  | var i => exact l i
  | tuple _ _ h k => exact (pair_match h k).trans (B.pairEq _ _)

theorem codeTest (R : Basis P C) (f : Shelf.Ask B.shelf n) (l : related v e) :
    f.force R v = B.check R (B.test f) e := by
  induction f with
  | mem x y =>
    simp only [Shelf.Ask.force,test,check,R.memSame (align x l) (align y l)]
  | eq x y =>
    simp only [Shelf.Ask.force,test,check,R.eqSame (align x l) (align y l)]
  | both f g h k =>
    funext p
    simp only [Shelf.Ask.force,test,check,h l,k l]
  | neg f h =>
    funext p
    simp only [Shelf.Ask.force,test,check,h l]
  | ex f h =>
    funext p
    simp only [Shelf.Ask.force,test,check]
    apply propext
    constructor
    · rintro ⟨u,k⟩
      rw [h (follow l (B.keyEq u))] at k
      exact ⟨_,k⟩
    rintro ⟨a,k⟩
    refine ⟨B.entry a,?_⟩
    rwa [h (follow l (u:=B.entry a) (a:=a) (Eqv.refl _))]


def ofMatrix (X : Type 1) : {n : Nat} → Material.Matrix n → Test X n
  | _,.mem i j => .mem (.var i) (.var j)
  | _,.eq i j => .eq (.var i) (.var j)
  | _,.both f g => .both (ofMatrix X f) (ofMatrix X g)
  | _,.neg f => .neg (ofMatrix X f)
  | _,.ex f => .ex (ofMatrix X f)

theorem matrixCode (B : Catalogue C X) (f : Material.Matrix n) :
    B.test (B.shelf.query f) = ofMatrix X f := by
  induction f with
  | mem => rfl
  | eq => rfl
  | both _ _ h k => rw [Shelf.query,test,ofMatrix,h,k]
  | neg _ h => rw [Shelf.query,test,ofMatrix,h]
  | ex _ h => rw [Shelf.query,test,ofMatrix,h]

def askAt (B : Catalogue C X) (R : Basis P C) (f : Material.Task)
    (w : Fin f.arity → X) (i j : X) :=
  B.check R (ofMatrix X f.matrix) (add (add w i) j)

theorem sameRequest (R : Basis P C) (f : Material.Task)
    {w : Fin f.arity → B.shelf.Old} {t : Fin f.arity → X} (k : related w t)
    {u y : B.shelf.Old} (h : u.val ≈ₜ B.tree a) (l : y.val ≈ₜ B.tree b) :
    Shelf.request R f w u y = B.askAt R f t a b := by
  unfold Shelf.request askAt
  rw [codeTest R _ (follow (follow k h) l),matrixCode]

end Catalogue
end
end SymmetricTree

#print axioms SymmetricTree.Catalogue.codeTest
