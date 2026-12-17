import ComparatorChallenges.PartitionPrinciple.Language

/-! Finite classical natural deductions for the language of membership.
Renaming acts on all free variables. The existential elimination rule
uses index zero for its fresh variable and shifts the entire context. -/
namespace ChoiceProofs
namespace Formula
variable {n m : Nat}

def lift (f : Fin n → Fin m) : Fin (n+1) → Fin (m+1) :=
  Fin.cases 0 (fun i => (f i).succ)

def rename : {n m : Nat} → (Fin n → Fin m) → Formula n → Formula m
  | _,_,f,.mem i j => .mem (f i) (f j)
  | _,_,f,.eq i j => .eq (f i) (f j)
  | _,_,f,.and p q => .and (rename f p) (rename f q)
  | _,_,f,.neg p => .neg (rename f p)
  | _,_,f,.ex p => .ex (rename (lift f) p)

def atVar (p : Formula (n+1)) (i : Fin n) : Formula n :=
  rename (Fin.cases i id) p

def weaken (p : Formula n) : Formula (n+1) := rename Fin.succ p

def imp (p q : Formula n) := (p.and q.neg).neg
def iff (p q : Formula n) := (p.imp q).and (q.imp p)
def or (p q : Formula n) := (p.neg.and q.neg).neg
def all (p : Formula (n+1)) := p.neg.ex.neg

def close : {n : Nat} → Formula n → Formula 0
  | 0,p => p
  | _+1,p => close p.all

end Formula
namespace Logic

abbrev Sentence := Formula 0

def trueIn (E : Relation) (p : Sentence) := holds E p Fin.elim0

abbrev Theory := Sentence → Prop

/-- Axioms of T are closed. Temporary assumptions Γ all have the same
number of free variables as the conclusion. -/
inductive Derives (T : Theory) : {k : Nat} → List (Formula k) → Formula k → Prop where
  | theory {s : Sentence} : T s → Derives T [] s
  | hyp {n : Nat} {Γ : List (Formula n)} {p : Formula n} : p ∈ Γ → Derives T Γ p
  | weaken {n : Nat} {Γ Δ : List (Formula n)} {p : Formula n} :
      Γ ⊆ Δ → Derives T Γ p → Derives T Δ p
  | rename {n m : Nat} {Γ : List (Formula n)} {p : Formula n}
      (f : Fin n → Fin m) : Derives T Γ p →
      Derives T (Γ.map (Formula.rename f)) (p.rename f)
  | nonempty {n : Nat} {Γ : List (Formula n)} {p : Formula n} :
      Derives T (Γ.map Formula.weaken) p.weaken → Derives T Γ p
  | cut {n : Nat} {Γ : List (Formula n)} {p q : Formula n} :
      Derives T Γ p → Derives T (p :: Γ) q → Derives T Γ q
  | andI {n : Nat} {Γ : List (Formula n)} {p q : Formula n} :
      Derives T Γ p → Derives T Γ q → Derives T Γ (p.and q)
  | andL {n : Nat} {Γ : List (Formula n)} {p q : Formula n} :
      Derives T Γ (p.and q) → Derives T Γ p
  | andR {n : Nat} {Γ : List (Formula n)} {p q : Formula n} :
      Derives T Γ (p.and q) → Derives T Γ q
  | negI {n : Nat} {Γ : List (Formula n)} {p q : Formula n} :
      Derives T (p :: Γ) q → Derives T (p :: Γ) q.neg → Derives T Γ p.neg
  | absurd {n : Nat} {Γ : List (Formula n)} {p q r : Formula n} :
      Derives T Γ p → Derives T Γ p.neg → Derives T Γ r
  | classical {n : Nat} {Γ : List (Formula n)} {p : Formula n} :
      Derives T Γ p.neg.neg → Derives T Γ p
  | exI {n : Nat} {Γ : List (Formula n)} {a : Formula (n+1)}
      (i : Fin n) : Derives T Γ (a.atVar i) → Derives T Γ a.ex
  | exE {n : Nat} {Γ : List (Formula n)} {p : Formula n} {a : Formula (n+1)} :
      Derives T Γ a.ex → Derives T (a :: Γ.map Formula.weaken) p.weaken →
      Derives T Γ p
  | refl {n : Nat} {Γ : List (Formula n)}
      (i : Fin n) : Derives T Γ (.eq i i)
  | subst {n : Nat} {Γ : List (Formula n)} {i j : Fin n}
      (a : Formula (n+1)) : Derives T Γ (.eq i j) → Derives T Γ (a.atVar i) →
      Derives T Γ (a.atVar j)

def Proves (T : Theory) (s : Sentence) := Derives T [] s

def Consistent (T : Theory) := ¬∃ s, Proves T s ∧ Proves T s.neg

def models (E : Relation) (T : Theory) := ∀ s, T s → trueIn E s

end Logic
end ChoiceProofs
