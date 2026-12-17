import FJ.SetTheory.PartitionPrinciple.Logic.ProofPrinciples

/-! The ZF axioms, including universal closures of Separation and
Replacement with any finite number of parameters. -/
namespace ChoiceProofs.Logic
open Formula

variable {E : Relation} {n : Nat}

def extensionality : Sentence :=
  .all (.all ((Formula.all ((mem v0 v2).iff (mem v0 v1))).imp (eq v1 v0)))

def empty : Sentence := .ex (.all (mem v0 v1).neg)

def pairing : Sentence := .all (.all (.ex (pairSet v0 v2 v1)))

def union : Sentence :=
  .all (.ex (.all ((mem v0 v1).iff (.ex ((mem v0 v3).and (mem v1 v0))))))

def power : Sentence :=
  .all (.ex (.all ((mem v0 v1).iff (.all ((mem v0 v1).imp (mem v0 v3))))))

def infinity : Sentence :=
  .ex (.and (.ex ((mem v0 v1).and (.all (mem v0 v1).neg)))
    (.all ((mem v0 v1).imp (.ex ((mem v0 v2).and
      (.all ((mem v0 v1).iff ((mem v0 v2).or (eq v0 v2)))))))))

def foundation : Sentence :=
  .all ((Formula.ex (mem v0 v1)).imp
    (.ex ((mem v0 v1).and (.all ((mem v0 v1).imp (mem v0 v2).neg)))))

-- The matrix sees x followed by the free parameters. The intervening
-- variables name the domain and the subset being separated.
def sepInstance (p : Formula (n+1)) : Sentence :=
  close (n:=n) (.all (.ex (.all ((mem v0 v1).iff ((mem v0 v2).and
    (rename (Fin.cases v0 up3) p))))))

theorem sepTruth (p : Formula (n+1)) :
    trueIn E (sepInstance p) ↔ ∀ (v : Fin n → Nat) a, ∃ b,
      ∀ x, E x b ↔ E x a ∧ holds E p (extend v x) := by
  have h (v : Fin n → Nat) (a b x : Nat) :
      extend (extend (extend v a) b) x ∘ (Fin.cases 0 up3 : Fin (n+1) → Fin (n+3)) =
        extend v x := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => simp only [Function.comp_apply,Fin.cases_succ,up3,extended]
  simp only [holds, holds_iff, holds_all, first, extended, v0, v1, v2, sepInstance,
    holds_close, holds_rename, h]

-- The two newest places in p are y and x, in that order.
def applied (p : Formula (n+2)) (x y : Fin (n+4)) : Formula (n+4) :=
  rename (Fin.cases y (Fin.cases x up4)) p

theorem appliedTruth (p : Formula (n+2)) (x y : Fin (n+4)) (v : Fin n → Nat)
    (a b c d : Nat) :
    let w := extend (extend (extend (extend v a) b) c) d
    holds E (applied p x y) w ↔ holds E p (extend (extend v (w x)) (w y)) := by
  intro w
  rw [applied,holds_rename]
  apply iff_of_eq
  apply congrArg (holds E p)
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j =>
    cases j using Fin.cases with
    | zero => rfl
    | succ k => simp only [w,Function.comp_apply,Fin.cases_succ,up4,extended]

def singleValued (p : Formula (n+2)) : Formula (n+1) :=
  .all ((mem v0 v1).imp (.all (.all ((applied p v2 v1).imp
    ((applied p v2 v0).imp (eq v1 v0))))))

def repInstance (p : Formula (n+2)) : Sentence :=
  close (n:=n) (.all ((singleValued p).imp
    (.ex (.all ((mem v0 v1).iff (.ex ((mem v0 v3).and (applied p v0 v1))))))))

theorem repTruth (p : Formula (n+2)) :
    trueIn E (repInstance p) ↔ ∀ (v : Fin n → Nat) a,
      (∀ x, E x a → ∀ y z, holds E p (extend (extend v x) y) →
        holds E p (extend (extend v x) z) → y = z) →
      ∃ b, ∀ y, E y b ↔ ∃ x, E x a ∧ holds E p (extend (extend v x) y) := by
  simp only [holds, holds_imp, holds_iff, holds_all, first, extended, v0, v1, v2, v3,
    repInstance, holds_close, singleValued, appliedTruth]

inductive Axiom : Sentence → Prop where
  | ext : Axiom extensionality
  | zero : Axiom empty
  | pair : Axiom pairing
  | union : Axiom union
  | power : Axiom power
  | infinity : Axiom infinity
  | foundation : Axiom foundation
  | separation {n : Nat} (p : Formula (n+1)) : Axiom (sepInstance p)
  | replacement {n : Nat} (p : Formula (n+2)) : Axiom (repInstance p)

theorem zf_truth : (∀ s, Axiom s → trueIn E s) ↔ ZF E := by
  constructor
  · intro h
    constructor
    · simpa only [trueIn, extensionality, holds, holds_all, v0, first,
        holds_iff, holds_imp, v1, v2, extended]
        using h _ .ext
    · simpa only [trueIn, empty, holds, holds_all, v0, first,
        v1, extended]
        using h _ .zero
    · simpa only [trueIn, pairing, holds, holds_all, v0, first,
        v1, v2, extended, holds_pairSet]
        using h _ .pair
    · simpa only [trueIn, union, holds, holds_all, v0, first,
        v1, v2, v3, extended, holds_iff]
        using h _ .union
    · simpa only [trueIn, power, holds, holds_all, v0, first,
        v1, v2, v3, extended, holds_iff, holds_imp]
        using h _ .power
    · simpa only [trueIn, infinity, holds, holds_all, v0, first,
        v1, v2, extended, holds_iff, holds_imp, holds_or]
        using h _ .infinity
    · simpa only [trueIn, foundation, holds, holds_all, v0, first,
        v1, v2, extended, holds_imp]
        using h _ .foundation
    · exact fun _ p => (sepTruth p).mp (h _ (.separation p))
    exact fun _ p => (repTruth p).mp (h _ (.replacement p))
  intro h s t
  cases t with
  | ext => simpa only [trueIn, extensionality, holds, holds_all, v0, first,
        holds_iff, holds_imp, v1, v2, extended]
      using h.extensionality
  | zero => simpa only [trueIn, empty, holds, holds_all, v0, first,
        v1, extended]
      using h.empty
  | pair => simpa only [trueIn, pairing, holds, holds_all, v0, first,
        v1, v2, extended, holds_pairSet]
      using h.pairing
  | union => simpa only [trueIn, union, holds, holds_all, v0, first,
        v1, v2, v3, extended, holds_iff]
      using h.union
  | power => simpa only [trueIn, power, holds, holds_all, v0, first,
        v1, v2, v3, extended, holds_iff, holds_imp]
      using h.power
  | infinity => simpa only [trueIn, infinity, holds, holds_all, v0, first,
        v1, v2, extended, holds_iff, holds_imp, holds_or]
      using h.infinity
  | foundation => simpa only [trueIn, foundation, holds, holds_all, v0, first,
        v1, v2, extended, holds_imp]
      using h.foundation
  | separation p => exact (sepTruth p).mpr (h.separation _ p)
  | replacement p => exact (repTruth p).mpr (h.replacement _ p)

end ChoiceProofs.Logic

